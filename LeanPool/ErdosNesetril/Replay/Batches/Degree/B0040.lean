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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.Extensions
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P001
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P002
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P005
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeDirect
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P022

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0040 -/
section
/- ENReplay.Batches.Degree.B0040 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows02560


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01403 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2819417) 67108864, degreeTerms% "01403 1;01408 \
    -1;04115 -1;04359 -1;05629 -1;06753 -1;05643 -1;06759 -1;08437 -1;09297 -1;07239 -1;07774 -1;0\
    9973 -1;10613 -1;09980 -1;10620 -1;11064 -1;11466 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01408 P002.0708;04115 P002.0711;04359 P002.0712;05629 P002.0713;06753 P002.0714;05643 P002.071\
    5;06759 P002.0716;08437 P002.0717;09297 P002.0718;07239 P002.0719;07774 P002.0720;09973 P002.0\
    721;10613 P002.0722;09980 P002.0723;10620 P002.0724;11064 P002.0725;11466 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01403 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3368815) 33554432, degreeTerms% "01403 1;01407 \
    -1;04243 -1;04359 -1;06311 -1;06753 -1;06325 -1;06759 -1;09141 -1;09297 -1;07587 -1;07774 -1;1\
    0332 -1;10613 -1;10339 -1;10620 -1;11241 -1;11466 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01407 P002.0708;04243 P002.0760;04359 P002.0712;06311 P002.0728;06753 P002.0714;06325 P002.072\
    9;06759 P002.0716;09141 P002.0730;09297 P002.0718;07587 P002.0731;07774 P002.0720;10332 P002.0\
    732;10613 P002.0722;10339 P002.0748;10620 P002.0724;11241 P002.0734;11466 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01403 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1652163) 67108864, degreeTerms% "01403 1;01406 \
    -1;05035 -1;05629 -1;06311 -1;06753 -1;07466 -1;08437 -1;09141 -1;09297 -1;09773 -1;09973 -1;1\
    0332 -1;10613 -1;10970 -1;11064 -1;11241 -1;11466 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01406 P002.0708;05035 P002.0751;05629 P002.0713;06311 P002.0728;06753 P002.0714;07466 P002.073\
    6;08437 P002.0717;09141 P002.0730;09297 P002.0718;09773 P002.0737;09973 P002.0721;10332 P002.0\
    732;10613 P002.0722;10970 P002.0738;11064 P002.0725;11241 P002.0734;11466 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01403 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1831017) 67108864, degreeTerms% "01403 1;01405 \
    -1;05061 -1;05643 -1;06325 -1;06759 -1;07466 -1;08437 -1;09141 -1;09297 -1;09780 -1;09980 -1;1\
    0339 -1;10620 -1;10970 -1;11064 -1;11241 -1;11466 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01405 P002.0708;05061 P002.0739;05643 P002.0715;06325 P002.0729;06759 P002.0716;07466 P002.073\
    6;08437 P002.0717;09141 P002.0730;09297 P002.0718;09780 P002.0750;09980 P002.0723;10339 P002.0\
    748;10620 P002.0724;10970 P002.0738;11064 P002.0725;11241 P002.0734;11466 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01403 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-18927909) 67108864, degreeTerms% "01403 1;0\
    1404 -1;07030 -1;07239 -1;07587 -1;07774 -1;09773 -1;09973 -1;10332 -1;10613 -1;09780 -1;0\
    9980 -1;10339 -1;10620 -1;10970 -1;11064 -1;11241 -1;11466 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01404 P002.0708;07030 P002.0741;07239 P002.0719;07587 P002.0731;07774 P002.0720;09773 P002.073\
    7;09973 P002.0721;10332 P002.0732;10613 P002.0722;09780 P002.0750;09980 P002.0723;10339 P002.0\
    748;10620 P002.0724;10970 P002.0738;11064 P002.0725;11241 P002.0734;11466 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-559636232588699190337115915366005)
    5111167220120220946834707324076032, degreeTerms%
    "04109 1;04115 -1;15998 -1;16072 -1;16367 -1;16631 -1;16369 -1;16632 -1;17713 -1;17885 -1;\
      16819 -1;17177 -1;18326 -1;18768 -1;18327 -1;18769 -1;19245 -1;19783 -1;16828 -1;17188 -\
      1;18331 -1;18774 -1;18332 -1;18775 -1;19249 -1;19788 -1;19919 -1;19970 -1;20262 -1;2053\
      2 -1;20263 -1;20533 -1;20687 -1;20754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04115 P002.0711;15998 P005.1691;16072 P005.1692;16367 P005.1693;16631 P005.1694;16369 P005.169\
    5;16632 P005.1696;17713 P005.1697;17885 P005.1698;16819 P005.1699;17177 P005.1700;18326 P005.1\
    701;18768 P005.1702;18327 P005.1703;18769 P005.1704;19245 P005.1705;19783 P005.1706;16828 P005\
    .1707;17188 P005.1708;18331 P005.1709;18774 P005.1710;18332 P005.1711;18775 P005.1712;19249 P0\
    05.1713;19788 P005.1714;19919 P005.1715;19970 P005.1716;20262 P005.1717;20532 P005.1718;20263 \
    P005.1719;20533 P005.1720;20687 P005.1721;20754 P005.1722"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At0
      witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (747813260526801538596647141352301)
    5111167220120220946834707324076032, degreeTerms%
    "04109 1;04114 -1;16040 -1;16072 -1;16565 -1;16631 -1;16567 -1;16632 -1;17860 -1;17885 -1;\
      17115 -1;17177 -1;18719 -1;18768 -1;18720 -1;18769 -1;19741 -1;19783 -1;17126 -1;17188 -\
      1;18725 -1;18774 -1;18726 -1;18775 -1;19746 -1;19788 -1;19944 -1;19970 -1;20484 -1;2053\
      2 -1;20485 -1;20533 -1;20717 -1;20754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04114 P002.0711;16040 P005.1723;16072 P005.1692;16565 P005.1724;16631 P005.1694;16567 P005.172\
    5;16632 P005.1696;17860 P005.1726;17885 P005.1698;17115 P005.1727;17177 P005.1700;18719 P005.1\
    728;18768 P005.1702;18720 P005.1759;18769 P005.1704;19741 P005.1730;19783 P005.1706;17126 P005\
    .1731;17188 P005.1708;18725 P005.1732;18774 P005.1710;18726 P005.1767;18775 P005.1712;19746 P0\
    05.1734;19788 P005.1714;19944 P005.1760;19970 P005.1716;20484 P005.1736;20532 P005.1718;20485 \
    P005.1737;20533 P005.1720;20717 P005.1738;20754 P005.1722"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At1
      witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2411249445221223008383661875679755)
    15333501660360662840504121972228096, degreeTerms%
    "04109 1;04113 -1;16273 -1;16367 -1;16565 -1;16631 -1;17674 -1;17713 -1;17860 -1;17885 -1;\
      18285 -1;18326 -1;18719 -1;18768 -1;19211 -1;19245 -1;19741 -1;19783 -1;18290 -1;18331 -\
      1;18725 -1;18774 -1;19215 -1;19249 -1;19746 -1;19788 -1;20223 -1;20262 -1;20484 -1;2053\
      2 -1;20668 -1;20687 -1;20717 -1;20754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04113 P002.0711;16273 P005.1739;16367 P005.1693;16565 P005.1724;16631 P005.1694;17674 P005.174\
    0;17713 P005.1697;17860 P005.1726;17885 P005.1698;18285 P005.1741;18326 P005.1701;18719 P005.1\
    728;18768 P005.1702;19211 P005.1742;19245 P005.1705;19741 P005.1730;19783 P005.1706;18290 P005\
    .1743;18331 P005.1709;18725 P005.1732;18774 P005.1710;19215 P005.1744;19249 P005.1713;19746 P0\
    05.1734;19788 P005.1714;20223 P005.1745;20262 P005.1717;20484 P005.1736;20532 P005.1718;20668 \
    P005.1746;20687 P005.1721;20717 P005.1738;20754 P005.1722"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At2
      witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-8083497) 67108864, degreeTerms% "04109 1;04\
    112 -1;16275 -1;16369 -1;16567 -1;16632 -1;17674 -1;17713 -1;17860 -1;17885 -1;18286 -1;18\
    327 -1;18720 -1;18769 -1;19211 -1;19245 -1;19741 -1;19783 -1;18291 -1;18332 -1;18726 -1;18\
    775 -1;19215 -1;19249 -1;19746 -1;19788 -1;20224 -1;20263 -1;20485 -1;20533 -1;20668 -1;20\
    687 -1;20717 -1;20754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04112 P002.0711;16275 P005.1747;16369 P005.1695;16567 P005.1725;16632 P005.1696;17674 P005.174\
    0;17713 P005.1697;17860 P005.1726;17885 P005.1698;18286 P005.1761;18327 P005.1703;18720 P005.1\
    759;18769 P005.1704;19211 P005.1742;19245 P005.1705;19741 P005.1730;19783 P005.1706;18291 P005\
    .1768;18332 P005.1711;18726 P005.1767;18775 P005.1712;19215 P005.1744;19249 P005.1713;19746 P0\
    05.1734;19788 P005.1714;20224 P005.1750;20263 P005.1719;20485 P005.1737;20533 P005.1720;20668 \
    P005.1746;20687 P005.1721;20717 P005.1738;20754 P005.1722"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At3
      witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1162133) 67108864, degreeTerms% "04109 1;04\
    111 -1;16776 -1;16819 -1;17115 -1;17177 -1;18285 -1;18326 -1;18719 -1;18768 -1;18286 -1;18\
    327 -1;18720 -1;18769 -1;19211 -1;19245 -1;19741 -1;19783 -1;19898 -1;19919 -1;19944 -1;19\
    970 -1;20223 -1;20262 -1;20484 -1;20532 -1;20224 -1;20263 -1;20485 -1;20533 -1;20668 -1;20\
    687 -1;20717 -1;20754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04111 P002.0711;16776 P005.1752;16819 P005.1699;17115 P005.1727;17177 P005.1700;18285 P005.174\
    1;18326 P005.1701;18719 P005.1728;18768 P005.1702;18286 P005.1761;18327 P005.1703;18720 P005.1\
    759;18769 P005.1704;19211 P005.1742;19245 P005.1705;19741 P005.1730;19783 P005.1706;19898 P005\
    .1762;19919 P005.1715;19944 P005.1760;19970 P005.1716;20223 P005.1745;20262 P005.1717;20484 P0\
    05.1736;20532 P005.1718;20224 P005.1750;20263 P005.1719;20485 P005.1737;20533 P005.1720;20668 \
    P005.1746;20687 P005.1721;20717 P005.1738;20754 P005.1722"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At4
      witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (8506545) 67108864, degreeTerms% "04109 1;04\
    110 -1;16785 -1;16828 -1;17126 -1;17188 -1;18290 -1;18331 -1;18725 -1;18774 -1;18291 -1;18\
    332 -1;18726 -1;18775 -1;19215 -1;19249 -1;19746 -1;19788 -1;19898 -1;19919 -1;19944 -1;19\
    970 -1;20223 -1;20262 -1;20484 -1;20532 -1;20224 -1;20263 -1;20485 -1;20533 -1;20668 -1;20\
    687 -1;20717 -1;20754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04110 P002.0711;16785 P005.1763;16828 P005.1707;17126 P005.1731;17188 P005.1708;18290 P005.174\
    3;18331 P005.1709;18725 P005.1732;18774 P005.1710;18291 P005.1768;18332 P005.1711;18726 P005.1\
    767;18775 P005.1712;19215 P005.1744;19249 P005.1713;19746 P005.1734;19788 P005.1714;19898 P005\
    .1762;19919 P005.1715;19944 P005.1760;19970 P005.1716;20223 P005.1745;20262 P005.1717;20484 P0\
    05.1736;20532 P005.1718;20224 P005.1750;20263 P005.1719;20485 P005.1737;20533 P005.1720;20668 \
    P005.1746;20687 P005.1721;20717 P005.1738;20754 P005.1722"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.DegreeTransfer.Extensions.x4Mask126At5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00472 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-94947) 4194304, degreeTerms% "00472 1;0047\
    3 -1;01429 -1;01704 -1;02634 -1;03103 -1;02783 -1;03228 -1;03223 -1;03605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00473 P002.0695;01429 P002.0704;02634 P002.0705;02783 P002.0706;03223 P002.0761;01704 P002.070\
    0;03103 P002.0701;03228 P002.0702;03605 P002.0703"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00472 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3206549) 67108864, degreeTerms% "00472 1;0047\
    6 -1;01286 -1;01704 -1;02557 -1;03103 -1;02629 -1;03228 -1;03091 -1;03605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00476 P002.0695;01286 P002.0696;02557 P002.0697;02629 P002.0698;03091 P002.0699;01704 P002.070\
    0;03103 P002.0701;03228 P002.0702;03605 P002.0703"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00472 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-91431) 16777216, degreeTerms% "00472 1;00485 -\
    1;01277 -1;02634 -1;02557 -1;03103 -1;01696 -1;03223 -1;03091 -1;03605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00485 P002.0762;01277 P002.0708;01696 P002.0763;02557 P002.0697;03091 P002.0699;02634 P002.070\
    5;03223 P002.0761;03103 P002.0701;03605 P002.0703"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00472 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-602659) 33554432, degreeTerms% "00472 1;00481 \
    -1;01414 -1;02783 -1;02629 -1;03228 -1;01696 -1;03223 -1;03091 -1;03605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00481 P002.0695;01414 P002.0710;01696 P002.0763;02629 P002.0698;03091 P002.0699;02783 P002.070\
    6;03223 P002.0761;03228 P002.0702;03605 P002.0703"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01424 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1488149) 67108864, degreeTerms% "01424 1;0\
    1429 -1;04121 -1;04365 -1;05650 -1;06772 -1;05685 -1;06798 -1;08471 -1;09351 -1;07280 -1;0\
    7847 -1;10036 -1;10711 -1;10050 -1;10725 -1;11070 -1;11473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01429 P002.0708;04121 P002.0711;04365 P002.0712;05650 P002.0713;06772 P002.0714;05685 P002.071\
    5;06798 P002.0716;08471 P002.0717;09351 P002.0718;07280 P002.0719;07847 P002.0720;10036 P002.0\
    721;10711 P002.0722;10050 P002.0723;10725 P002.0724;11070 P005.1769;11473 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02576


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01424 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2710775) 67108864, degreeTerms% "01424 1;01428 \
    -1;04214 -1;04365 -1;06339 -1;06772 -1;06388 -1;06798 -1;09160 -1;09351 -1;07599 -1;07847 -1;1\
    0379 -1;10711 -1;10405 -1;10725 -1;11248 -1;11473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01428 P002.0708;04214 P002.0760;04365 P002.0712;06339 P002.0728;06772 P002.0714;06388 P002.072\
    9;06798 P002.0716;09160 P002.0730;09351 P002.0718;07599 P002.0764;07847 P002.0720;10379 P002.0\
    732;10711 P002.0722;10405 P002.0748;10725 P002.0724;11248 P002.0734;11473 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01424 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-110165) 16777216, degreeTerms% "01424 1;01427 -\
    1;05017 -1;05650 -1;06339 -1;06772 -1;07442 -1;08471 -1;09160 -1;09351 -1;09761 -1;10036 -1;10\
    379 -1;10711 -1;10958 -1;11070 -1;11248 -1;11473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01427 P002.0708;05017 P002.0751;05650 P002.0713;06339 P002.0728;06772 P002.0714;07442 P002.073\
    6;08471 P002.0717;09160 P002.0730;09351 P002.0718;09761 P002.0737;10036 P002.0721;10379 P002.0\
    732;10711 P002.0722;10958 P005.1770;11070 P005.1769;11248 P002.0734;11473 P002.0726"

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

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01424 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-190359) 16777216, degreeTerms% "01424 1;01426 -\
    1;05065 -1;05685 -1;06388 -1;06798 -1;07442 -1;08471 -1;09160 -1;09351 -1;09795 -1;10050 -1;10\
    405 -1;10725 -1;10958 -1;11070 -1;11248 -1;11473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01426 P002.0708;05065 P005.1766;05685 P002.0715;06388 P002.0729;06798 P002.0716;07442 P002.073\
    6;08471 P002.0717;09160 P002.0730;09351 P002.0718;09795 P002.0765;10050 P002.0723;10405 P002.0\
    748;10725 P002.0724;10958 P005.1770;11070 P005.1769;11248 P002.0734;11473 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01424 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2529709) 67108864, degreeTerms% "01424 1;01425 \
    -1;07077 -1;07280 -1;07599 -1;07847 -1;09761 -1;10036 -1;10379 -1;10711 -1;09795 -1;10050 -1;1\
    0405 -1;10725 -1;10958 -1;11070 -1;11248 -1;11473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01425 P002.0708;07077 P002.0741;07280 P002.0719;07599 P002.0764;07847 P002.0720;09761 P002.073\
    7;10036 P002.0721;10379 P002.0732;10711 P002.0722;09795 P002.0765;10050 P002.0723;10405 P002.0\
    748;10725 P002.0724;10958 P005.1770;11070 P005.1769;11248 P002.0734;11473 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04116 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3230851720862695222983033915491)
    20282409603651670423947251286016, degreeTerms%
    "04116 1;04121 -1;15999 -1;16073 -1;16370 -1;16634 -1;16375 -1;16638 -1;17718 -1;17893 -1;\
      16830 -2;17193 -2;18340 -2;18788 -2;18342 -2;18790 -2;19257 -2;19800 -2;19923 -1;19977 -\
      1;20272 -1;20547 -1;20274 -1;20549 -1;20688 -1;20755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04121 P002.0711;15999 P005.1691;16073 P005.1692;16370 P005.1693;16634 P005.1694;16375 P005.169\
    5;16638 P005.1696;17718 P005.1697;17893 P005.1698;16830 P005.1699;17193 P005.1700;18340 P005.1\
    701;18788 P005.1702;18342 P005.1703;18790 P005.1704;19257 P005.1705;19800 P005.1706;16830 P005\
    .1707;17193 P005.1708;18340 P005.1709;18788 P005.1710;18342 P005.1711;18790 P005.1712;19257 P0\
    05.1713;19800 P005.1714;19923 P005.1715;19977 P005.1716;20272 P005.1717;20547 P005.1718;20274 \
    P005.1719;20549 P005.1720;20688 P005.1721;20755 P005.1722"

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
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04116 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-350227) 16777216, degreeTerms% "04116 1;04120 -\
    1;16042 -1;16073 -1;16569 -1;16634 -1;16576 -1;16638 -1;17863 -1;17893 -1;17131 -2;17193 -2;18\
    730 -2;18788 -2;18734 -2;18790 -2;19758 -2;19800 -2;19949 -1;19977 -1;20499 -1;20547 -1;20501 \
    -1;20549 -1;20718 -1;20755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04120 P002.0711;16042 P005.1723;16073 P005.1692;16569 P005.1724;16634 P005.1694;16576 P005.172\
    5;16638 P005.1696;17863 P005.1726;17893 P005.1698;17131 P005.1727;17193 P005.1700;18730 P005.1\
    728;18788 P005.1702;18734 P005.1759;18790 P005.1704;19758 P005.1730;19800 P005.1706;17131 P005\
    .1731;17193 P005.1708;18730 P005.1732;18788 P005.1710;18734 P005.1767;18790 P005.1712;19758 P0\
    05.1734;19800 P005.1714;19949 P005.1760;19977 P005.1716;20499 P005.1736;20547 P005.1718;20501 \
    P005.1737;20549 P005.1720;20718 P005.1738;20755 P005.1722"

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
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04116 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-780985657446971615434631101795)
    20282409603651670423947251286016, degreeTerms%
    "04116 1;04119 -1;16276 -1;16370 -1;16569 -1;16634 -1;17675 -1;17718 -1;17863 -1;17893 -1;\
      18292 -2;18340 -2;18730 -2;18788 -2;19223 -2;19257 -2;19758 -2;19800 -2;20233 -1;20272 -\
      1;20499 -1;20547 -1;20669 -1;20688 -1;20718 -1;20755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04119 P002.0711;16276 P005.1739;16370 P005.1693;16569 P005.1724;16634 P005.1694;17675 P005.174\
    0;17718 P005.1697;17863 P005.1726;17893 P005.1698;18292 P005.1741;18340 P005.1701;18730 P005.1\
    728;18788 P005.1702;19223 P005.1742;19257 P005.1705;19758 P005.1730;19800 P005.1706;18292 P005\
    .1743;18340 P005.1709;18730 P005.1732;18788 P005.1710;19223 P005.1744;19257 P005.1713;19758 P0\
    05.1734;19800 P005.1714;20233 P005.1745;20272 P005.1717;20499 P005.1736;20547 P005.1718;20669 \
    P005.1746;20688 P005.1721;20718 P005.1738;20755 P005.1722"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At2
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
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04116 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-4696177) 67108864, degreeTerms% "04116 1;04118 \
    -1;16281 -1;16375 -1;16576 -1;16638 -1;17675 -1;17718 -1;17863 -1;17893 -1;18296 -2;18342 -2;1\
    8734 -2;18790 -2;19223 -2;19257 -2;19758 -2;19800 -2;20235 -1;20274 -1;20501 -1;20549 -1;2066\
    9 -1;20688 -1;20718 -1;20755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04118 P002.0711;16281 P005.1747;16375 P005.1695;16576 P005.1725;16638 P005.1696;17675 P005.174\
    0;17718 P005.1697;17863 P005.1726;17893 P005.1698;18296 P005.1761;18342 P005.1703;18734 P005.1\
    759;18790 P005.1704;19223 P005.1742;19257 P005.1705;19758 P005.1730;19800 P005.1706;18296 P005\
    .1768;18342 P005.1711;18734 P005.1767;18790 P005.1712;19223 P005.1744;19257 P005.1713;19758 P0\
    05.1734;19800 P005.1714;20235 P005.1750;20274 P005.1719;20501 P005.1737;20549 P005.1720;20669 \
    P005.1746;20688 P005.1721;20718 P005.1738;20755 P005.1722"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At3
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
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04116 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (4931579) 67108864, degreeTerms% "04116 1;04117 -\
    1;16787 -1;16830 -1;17131 -1;17193 -1;18292 -1;18340 -1;18730 -1;18788 -1;18296 -1;18342 -1;18\
    734 -1;18790 -1;19223 -1;19257 -1;19758 -1;19800 -1;19901 -1;19923 -1;19949 -1;19977 -1;20233 \
    -1;20272 -1;20499 -1;20547 -1;20235 -1;20274 -1;20501 -1;20549 -1;20669 -1;20688 -1;20718 -1;2\
    0755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04117 P005.1751;16787 P005.1752;16830 P005.1699;17131 P005.1727;17193 P005.1700;18292 P005.174\
    1;18340 P005.1701;18730 P005.1728;18788 P005.1702;18296 P005.1761;18342 P005.1703;18734 P005.1\
    759;18790 P005.1704;19223 P005.1742;19257 P005.1705;19758 P005.1730;19800 P005.1706;19901 P005\
    .1762;19923 P005.1715;19949 P005.1760;19977 P005.1716;20233 P005.1745;20272 P005.1717;20499 P0\
    05.1736;20547 P005.1718;20235 P005.1750;20274 P005.1719;20501 P005.1737;20549 P005.1720;20669 \
    P005.1746;20688 P005.1721;20718 P005.1738;20755 P005.1722"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At4
      witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (4931579) 67108864, degreeTerms% "04116 1;04117 -\
    1;16787 -1;16830 -1;17131 -1;17193 -1;18292 -1;18340 -1;18730 -1;18788 -1;18296 -1;18342 -1;18\
    734 -1;18790 -1;19223 -1;19257 -1;19758 -1;19800 -1;19901 -1;19923 -1;19949 -1;19977 -1;20233 \
    -1;20272 -1;20499 -1;20547 -1;20235 -1;20274 -1;20501 -1;20549 -1;20669 -1;20688 -1;20718 -1;2\
    0755 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00499 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-5218591) 67108864, degreeTerms% "00499 1;0050\
    1 -1;01445 -1;01720 -1;02710 -2;03140 -2;03239 -1;03622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00501 P002.0695;01445 P002.0710;01720 P002.0709;02710 P002.0698;03140 P002.0699;02710 P002.074\
    2;03140 P002.0707;03239 P002.0766;03622 P002.0703"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00499 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1760405) 33554432, degreeTerms% "00499 1;0050\
    8 -1;01303 -1;01720 -1;02574 -2;03140 -2;03149 -1;03622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00508 P002.0695;01303 P002.0708;01720 P002.0709;02574 P002.0697;03140 P002.0699;02574 P002.070\
    5;03140 P002.0707;03149 P002.0701;03622 P002.0703"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00499 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-498769) 67108864, degreeTerms% "00499 1;00500 \
    -1;01335 -1;02710 -1;02574 -1;03140 -1;01728 -1;03239 -1;03149 -1;03622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00500 P002.0743;01335 P002.0696;02574 P002.0697;02710 P002.0698;03140 P002.0699;01728 P002.076\
    7;03149 P002.0701;03239 P002.0766;03622 P002.0703"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-498769) 67108864, degreeTerms% "00499 1;00500 \
    -1;01335 -1;02710 -1;02574 -1;03140 -1;01728 -1;03239 -1;03149 -1;03622 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01441 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1721181) 33554432, degreeTerms% "01441 1;0\
    1445 -1;04126 -1;04371 -1;05664 -2;06785 -2;08477 -1;09357 -1;07285 -1;07853 -1;10043 -2;1\
    0718 -2;11075 -1;11479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01445 P002.0708;04126 P002.0711;04371 P002.0712;05664 P002.0713;06785 P002.0714;05664 P002.071\
    5;06785 P002.0716;08477 P002.0717;09357 P002.0718;07285 P002.0719;07853 P002.0720;10043 P002.0\
    721;10718 P002.0722;10043 P002.0723;10718 P002.0724;11075 P005.1769;11479 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01441 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (697487) 67108864, degreeTerms% "01441 1;01444 -\
    1;04220 -1;04371 -1;06353 -2;06785 -2;09166 -1;09357 -1;07605 -1;07853 -1;10386 -2;10718 -2;11\
    254 -1;11479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01444 P002.0708;04220 P002.0760;04371 P002.0712;06353 P002.0728;06785 P002.0714;06353 P002.072\
    9;06785 P002.0716;09166 P002.0730;09357 P002.0718;07605 P002.0764;07853 P002.0720;10386 P002.0\
    732;10718 P002.0722;10386 P002.0748;10718 P002.0724;11254 P002.0734;11479 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02592


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01441 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (809743) 67108864, degreeTerms% "01441 1;0144\
    3 -1;05042 -1;05664 -1;06353 -1;06785 -1;07455 -1;08477 -1;09166 -1;09357 -1;09788 -1;1004\
    3 -1;10386 -1;10718 -1;10964 -1;11075 -1;11254 -1;11479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01443 P002.0745;05042 P002.0751;05664 P002.0713;06353 P002.0728;06785 P002.0714;07455 P002.073\
    6;08477 P002.0717;09166 P002.0730;09357 P002.0718;09788 P002.0737;10043 P002.0721;10386 P002.0\
    732;10718 P002.0722;10964 P005.1770;11075 P005.1769;11254 P002.0734;11479 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (809743) 67108864, degreeTerms% "01441 1;0144\
    3 -1;05042 -1;05664 -1;06353 -1;06785 -1;07455 -1;08477 -1;09166 -1;09357 -1;09788 -1;1004\
    3 -1;10386 -1;10718 -1;10964 -1;11075 -1;11254 -1;11479 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01441 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-5430639) 67108864, degreeTerms% "01441 1;01442 \
    -1;07083 -1;07285 -1;07605 -1;07853 -1;09788 -2;10043 -2;10386 -2;10718 -2;10964 -1;11075 -1;1\
    1254 -1;11479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01442 P002.0708;07083 P002.0741;07285 P002.0719;07605 P002.0764;07853 P002.0720;09788 P002.073\
    7;10043 P002.0721;10386 P002.0732;10718 P002.0722;09788 P002.0759;10043 P002.0723;10386 P002.0\
    748;10718 P002.0724;10964 P005.1770;11075 P005.1769;11254 P002.0734;11479 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04122 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1638693057539740945469371662585)
    20282409603651670423947251286016, degreeTerms%
    "04122 1;04126 -1;16000 -1;16074 -1;16372 -2;16636 -2;17719 -1;17894 -1;16831 -2;17194 -2;1834\
    1 -4;18789 -4;19258 -2;19801 -2;19924 -1;19978 -1;20273 -2;20548 -2;20689 -1;20756 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04126 P002.0711;16000 P005.1691;16074 P005.1692;16372 P005.1693;16636 P005.1694;16372 P005.169\
    5;16636 P005.1696;17719 P005.1697;17894 P005.1698;16831 P005.1699;17194 P005.1700;18341 P005.1\
    701;18789 P005.1702;18341 P005.1703;18789 P005.1704;19258 P005.1705;19801 P005.1706;16831 P005\
    .1707;17194 P005.1708;18341 P005.1709;18789 P005.1710;18341 P005.1711;18789 P005.1712;19258 P0\
    05.1713;19801 P005.1714;19924 P005.1715;19978 P005.1716;20273 P005.1717;20548 P005.1718;20273 \
    P005.1719;20548 P005.1720;20689 P005.1721;20756 P005.1722"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At0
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
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04122 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-406642564437763137076691027210045599)
    6928187166872959493434445777785061376, degreeTerms%
    "04122 1;04125 -1;16043 -1;16074 -1;16571 -2;16636 -2;17864 -1;17894 -1;17132 -2;17194 -2;1873\
    1 -4;18789 -4;19759 -2;19801 -2;19950 -1;19978 -1;20500 -2;20548 -2;20719 -1;20756 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04125 P002.0711;16043 P005.1723;16074 P005.1692;16571 P005.1724;16636 P005.1694;16571 P005.172\
    5;16636 P005.1696;17864 P005.1726;17894 P005.1698;17132 P005.1727;17194 P005.1700;18731 P005.1\
    728;18789 P005.1702;18731 P005.1759;18789 P005.1704;19759 P005.1730;19801 P005.1706;17132 P005\
    .1731;17194 P005.1708;18731 P005.1732;18789 P005.1710;18731 P005.1767;18789 P005.1712;19759 P0\
    05.1734;19801 P005.1714;19950 P005.1760;19978 P005.1716;20500 P005.1736;20548 P005.1718;20500 \
    P005.1737;20548 P005.1720;20719 P005.1738;20756 P005.1722"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At1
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
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04122 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-293757) 33554432, degreeTerms% "04122 1;04124 -\
    1;16278 -1;16372 -1;16571 -1;16636 -1;17677 -1;17719 -1;17864 -1;17894 -1;18293 -2;18341 -2;18\
    731 -2;18789 -2;19224 -2;19258 -2;19759 -2;19801 -2;20234 -1;20273 -1;20500 -1;20548 -1;20670 \
    -1;20689 -1;20719 -1;20756 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04124 P005.1756;16278 P005.1739;16372 P005.1693;16571 P005.1724;16636 P005.1694;17677 P005.174\
    0;17719 P005.1697;17864 P005.1726;17894 P005.1698;18293 P005.1741;18341 P005.1701;18731 P005.1\
    728;18789 P005.1702;19224 P005.1742;19258 P005.1705;19759 P005.1730;19801 P005.1706;18293 P005\
    .1743;18341 P005.1709;18731 P005.1732;18789 P005.1710;19224 P005.1744;19258 P005.1713;19759 P0\
    05.1734;19801 P005.1714;20234 P005.1745;20273 P005.1717;20500 P005.1736;20548 P005.1718;20670 \
    P005.1746;20689 P005.1721;20719 P005.1738;20756 P005.1722"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At2
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-293757) 33554432, degreeTerms% "04122 1;04124 -\
    1;16278 -1;16372 -1;16571 -1;16636 -1;17677 -1;17719 -1;17864 -1;17894 -1;18293 -2;18341 -2;18\
    731 -2;18789 -2;19224 -2;19258 -2;19759 -2;19801 -2;20234 -1;20273 -1;20500 -1;20548 -1;20670 \
    -1;20689 -1;20719 -1;20756 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04122 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-4326903) 67108864, degreeTerms% "04122 1;04123 \
    -1;16788 -1;16831 -1;17132 -1;17194 -1;18293 -2;18341 -2;18731 -2;18789 -2;19224 -1;19258 -1;1\
    9759 -1;19801 -1;19902 -1;19924 -1;19950 -1;19978 -1;20234 -2;20273 -2;20500 -2;20548 -2;2067\
    0 -1;20689 -1;20719 -1;20756 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04123 P005.1751;16788 P005.1752;16831 P005.1699;17132 P005.1727;17194 P005.1700;18293 P005.174\
    1;18341 P005.1701;18731 P005.1728;18789 P005.1702;18293 P005.1761;18341 P005.1703;18731 P005.1\
    759;18789 P005.1704;19224 P005.1742;19258 P005.1705;19759 P005.1730;19801 P005.1706;19902 P005\
    .1762;19924 P005.1715;19950 P005.1760;19978 P005.1716;20234 P005.1745;20273 P005.1717;20500 P0\
    05.1736;20548 P005.1718;20234 P005.1750;20273 P005.1719;20500 P005.1737;20548 P005.1720;20670 \
    P005.1746;20689 P005.1721;20719 P005.1738;20756 P005.1722"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask126At4
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-4326903) 67108864, degreeTerms% "04122 1;04123 \
    -1;16788 -1;16831 -1;17132 -1;17194 -1;18293 -2;18341 -2;18731 -2;18789 -2;19224 -1;19258 -1;1\
    9759 -1;19801 -1;19902 -1;19924 -1;19950 -1;19978 -1;20234 -2;20273 -2;20500 -2;20548 -2;2067\
    0 -1;20689 -1;20719 -1;20756 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00534 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-973801) 67108864, degreeTerms% "00534 1;00536 -\
    1;01461 -1;01757 -1;02805 -2;03284 -2;03535 -1;03651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00536 P001.0478;01461 P002.0768;01757 P002.0769;02805 P002.0770;03284 P002.0771;02805 P002.077\
    2;03284 P002.0773;03535 P002.0774;03651 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00534 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-43473) 16777216, degreeTerms% "00534 1;00539 -\
    1;01456 -1;01757 -1;02799 -2;03284 -2;03530 -1;03651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00539 P001.0478;01456 P002.0776;01757 P002.0769;02799 P002.0777;03284 P002.0771;02799 P002.077\
    8;03284 P002.0773;03530 P002.0779;03651 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00534 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1166481) 67108864, degreeTerms% "00534 1;0053\
    5 -1;02211 -1;02805 -1;02799 -1;03284 -1;03267 -1;03535 -1;03530 -1;03651 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00535 P001.0604;02211 P002.0780;02799 P002.0777;02805 P002.0770;03284 P002.0771;03267 P002.078\
    1;03530 P002.0779;03535 P002.0774;03651 P002.0775"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1166481) 67108864, degreeTerms% "00534 1;0053\
    5 -1;02211 -1;02805 -1;02799 -1;03284 -1;03267 -1;03535 -1;03530 -1;03651 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01457 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-724581) 33554432, degreeTerms% "01457 1;01461 \
    -1;04131 -1;04376 -1;05692 -2;06816 -2;08483 -1;09363 -1;07301 -1;07872 -1;10057 -2;10732 -2;1\
    1306 -1;11641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01461 P002.0776;04131 P002.0782;04376 P002.0783;05692 P002.0784;06816 P002.0785;05692 P002.078\
    6;06816 P002.0787;08483 P002.0788;09363 P002.0789;07301 P002.0790;07872 P002.0791;10057 P002.0\
    792;10732 P002.0793;10057 P002.0794;10732 P002.0795;11306 P002.0796;11641 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01457 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-228119) 16777216, degreeTerms% "01457 1;01460 \
    -1;04258 -1;04376 -1;06409 -2;06816 -2;09183 -1;09363 -1;07630 -1;07872 -1;10417 -2;10732 -2;1\
    1486 -1;11641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01460 P002.0776;04258 P002.0818;04376 P002.0783;06409 P002.0799;06816 P002.0785;06409 P002.080\
    0;06816 P002.0787;09183 P002.0801;09363 P002.0789;07630 P002.0819;07872 P002.0791;10417 P002.0\
    803;10732 P002.0793;10417 P002.0804;10732 P002.0795;11486 P002.0805;11641 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01457 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-288709) 67108864, degreeTerms% "01457 1;01459 \
    -1;05268 -1;05692 -1;06409 -1;06816 -1;08397 -1;08483 -1;09183 -1;09363 -1;09805 -1;10057 -1;1\
    0417 -1;10732 -1;11081 -1;11306 -1;11486 -1;11641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01459 P002.0806;05268 P002.0807;05692 P002.0784;06409 P002.0799;06816 P002.0785;08397 P002.080\
    8;08483 P002.0788;09183 P002.0801;09363 P002.0789;09805 P002.0809;10057 P002.0792;10417 P002.0\
    803;10732 P002.0793;11081 P002.0810;11306 P002.0796;11486 P002.0805;11641 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02608


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01457 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-288709) 67108864, degreeTerms% "01457 1;01459 -\
    1;05268 -1;05692 -1;06409 -1;06816 -1;08397 -1;08483 -1;09183 -1;09363 -1;09805 -1;10057 -1;10\
    417 -1;10732 -1;11081 -1;11306 -1;11486 -1;11641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01459 P002.0806;05268 P002.0807;05692 P002.0784;06409 P002.0799;06816 P002.0785;08397 P002.080\
    8;08483 P002.0788;09183 P002.0801;09363 P002.0789;09805 P002.0809;10057 P002.0792;10417 P002.0\
    803;10732 P002.0793;11081 P002.0810;11306 P002.0796;11486 P002.0805;11641 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01457 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-107599) 33554432, degreeTerms% "01457 1;01458 -\
    1;07102 -1;07301 -1;07630 -1;07872 -1;09805 -2;10057 -2;10417 -2;10732 -2;11081 -1;11306 -1;11\
    486 -1;11641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01458 P002.0776;07102 P002.0811;07301 P002.0790;07630 P002.0819;07872 P002.0791;09805 P002.080\
    9;10057 P002.0792;10417 P002.0803;10732 P002.0793;09805 P002.0812;10057 P002.0794;10417 P002.0\
    804;10732 P002.0795;11081 P002.0810;11306 P002.0796;11486 P002.0805;11641 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04127 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-269221) 16777216, degreeTerms% "04127 1;04131 -\
    1;16001 -1;16075 -1;16376 -2;16641 -2;17720 -1;17895 -1;16834 -2;17197 -2;18343 -4;18791 -4;19\
    301 -2;19853 -2;19925 -1;19979 -1;20323 -2;20608 -2;20727 -1;20784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04131 P002.0782;16001 P005.1771;16075 P005.1772;16376 P005.1773;16641 P005.1774;16376 P005.177\
    5;16641 P005.1776;17720 P005.1777;17895 P005.1778;16834 P005.1779;17197 P005.1780;18343 P005.1\
    781;18791 P005.1782;18343 P005.1783;18791 P005.1784;19301 P005.1785;19853 P005.1786;16834 P005\
    .1787;17197 P005.1788;18343 P005.1789;18791 P005.1790;18343 P005.1791;18791 P005.1792;19301 P0\
    05.1793;19853 P005.1794;19925 P005.1795;19979 P005.1796;20323 P005.1797;20608 P005.1798;20323 \
    P005.1799;20608 P005.1800;20727 P005.1801;20784 P005.1802"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At0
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04127 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-8825) 16777216, degreeTerms% "04127 1;04130 -1;\
    16046 -1;16075 -1;16579 -2;16641 -2;17867 -1;17895 -1;17135 -2;17197 -2;18736 -4;18791 -4;1980\
    2 -2;19853 -2;19952 -1;19979 -1;20550 -2;20608 -2;20757 -1;20784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04130 P002.0782;16046 P005.1803;16075 P005.1772;16579 P005.1804;16641 P005.1774;16579 P005.180\
    5;16641 P005.1776;17867 P005.1806;17895 P005.1778;17135 P005.1807;17197 P005.1780;18736 P005.1\
    808;18791 P005.1782;18736 P005.1809;18791 P005.1784;19802 P005.1810;19853 P005.1786;17135 P005\
    .1811;17197 P005.1788;18736 P005.1812;18791 P005.1790;18736 P005.1813;18791 P005.1792;19802 P0\
    05.1814;19853 P005.1794;19952 P005.1815;19979 P005.1796;20550 P005.1816;20608 P005.1798;20550 \
    P005.1817;20608 P005.1800;20757 P005.1818;20784 P005.1802"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At1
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04127 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-130717) 67108864, degreeTerms% "04127 1;04129 -\
    1;16311 -1;16376 -1;16579 -1;16641 -1;17706 -1;17720 -1;17867 -1;17895 -1;18298 -2;18343 -2;18\
    736 -2;18791 -2;19259 -2;19301 -2;19802 -2;19853 -2;20275 -1;20323 -1;20550 -1;20608 -1;20690 \
    -1;20727 -1;20757 -1;20784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04129 P005.1819;16311 P005.1820;16376 P005.1773;16579 P005.1804;16641 P005.1774;17706 P005.182\
    1;17720 P005.1777;17867 P005.1806;17895 P005.1778;18298 P005.1822;18343 P005.1781;18736 P005.1\
    808;18791 P005.1782;19259 P005.1823;19301 P005.1785;19802 P005.1810;19853 P005.1786;18298 P005\
    .1824;18343 P005.1789;18736 P005.1812;18791 P005.1790;19259 P005.1825;19301 P005.1793;19802 P0\
    05.1814;19853 P005.1794;20275 P005.1826;20323 P005.1797;20550 P005.1816;20608 P005.1798;20690 \
    P005.1827;20727 P005.1801;20757 P005.1818;20784 P005.1802"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At2
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-130717) 67108864, degreeTerms% "04127 1;04129 -\
    1;16311 -1;16376 -1;16579 -1;16641 -1;17706 -1;17720 -1;17867 -1;17895 -1;18298 -2;18343 -2;18\
    736 -2;18791 -2;19259 -2;19301 -2;19802 -2;19853 -2;20275 -1;20323 -1;20550 -1;20608 -1;20690 \
    -1;20727 -1;20757 -1;20784 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04127 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-19003) 2097152, degreeTerms% "04127 1;0412\
    8 -1;16791 -1;16834 -1;17135 -1;17197 -1;18298 -2;18343 -2;18736 -2;18791 -2;19259 -1;1930\
    1 -1;19802 -1;19853 -1;19904 -1;19925 -1;19952 -1;19979 -1;20275 -2;20323 -2;20550 -2;2060\
    8 -2;20690 -1;20727 -1;20757 -1;20784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04128 P005.1828;16791 P005.1829;16834 P005.1779;17135 P005.1807;17197 P005.1780;18298 P005.182\
    2;18343 P005.1781;18736 P005.1808;18791 P005.1782;18298 P005.1830;18343 P005.1783;18736 P005.1\
    809;18791 P005.1784;19259 P005.1823;19301 P005.1785;19802 P005.1810;19853 P005.1786;19904 P005\
    .1831;19925 P005.1795;19952 P005.1815;19979 P005.1796;20275 P005.1826;20323 P005.1797;20550 P0\
    05.1816;20608 P005.1798;20275 P005.1832;20323 P005.1799;20550 P005.1817;20608 P005.1800;20690 \
    P005.1827;20727 P005.1801;20757 P005.1818;20784 P005.1802"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At4
      witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-19003) 2097152, degreeTerms% "04127 1;0412\
    8 -1;16791 -1;16834 -1;17135 -1;17197 -1;18298 -2;18343 -2;18736 -2;18791 -2;19259 -1;1930\
    1 -1;19802 -1;19853 -1;19904 -1;19925 -1;19952 -1;19979 -1;20275 -2;20323 -2;20550 -2;2060\
    8 -2;20690 -1;20727 -1;20757 -1;20784 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00570 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1726771) 16777216, degreeTerms% "00570 1;00574 \
    -1;01482 -1;01774 -1;02818 -1;03306 -1;02860 -1;03322 -1;03560 -1;03685 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00574 P001.0478;01482 P002.0776;01774 P002.0769;02818 P002.0777;03306 P002.0771;02860 P002.077\
    8;03322 P002.0773;03560 P002.0813;03685 P002.0775"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00570 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-942625) 16777216, degreeTerms% "00570 1;00573 -\
    1;01513 -1;01774 -1;02875 -1;03306 -1;02896 -1;03322 -1;03575 -1;03685 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00573 P001.0478;01513 P002.0768;01774 P002.0769;02875 P002.0770;03306 P002.0771;02896 P002.077\
    2;03322 P002.0773;03575 P002.0774;03685 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00570 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2618799) 33554432, degreeTerms% "00570 1;0057\
    2 -1;02100 -1;02818 -1;02875 -1;03306 -1;03206 -1;03560 -1;03575 -1;03685 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00572 P001.0478;02100 P002.0780;02818 P002.0777;02875 P002.0770;03306 P002.0771;03206 P002.078\
    1;03560 P002.0813;03575 P002.0774;03685 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00570 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-7923517) 67108864, degreeTerms% "00570 1;0057\
    1 -1;02232 -1;02860 -1;02896 -1;03322 -1;03206 -1;03560 -1;03575 -1;03685 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00571 P001.0478;02232 P002.0814;02860 P002.0778;02896 P002.0772;03322 P002.0773;03206 P002.078\
    1;03560 P002.0813;03575 P002.0774;03685 P002.0775"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01477 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-377677) 33554432, degreeTerms% "01477 1;01482 \
    -1;04137 -1;04382 -1;05697 -1;06823 -1;05711 -1;06829 -1;08493 -1;09375 -1;07313 -1;07891 -1;1\
    0069 -1;10744 -1;10083 -1;10758 -1;11313 -1;11648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01482 P002.0776;04137 P002.0782;04382 P002.0783;05697 P002.0784;06823 P002.0785;05711 P002.078\
    6;06829 P002.0787;08493 P002.0815;09375 P002.0789;07313 P002.0790;07891 P002.0791;10069 P002.0\
    792;10744 P002.0793;10083 P002.0794;10758 P002.0795;11313 P002.0796;11648 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01477 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1453005) 67108864, degreeTerms% "01477 1;0\
    1481 -1;04265 -1;04382 -1;06416 -1;06823 -1;06423 -1;06829 -1;09190 -1;09375 -1;07643 -1;0\
    7891 -1;10424 -1;10744 -1;10438 -1;10758 -1;11493 -1;11648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01481 P002.0776;04265 P002.0798;04382 P002.0783;06416 P002.0799;06823 P002.0785;06423 P002.080\
    0;06829 P002.0787;09190 P002.0801;09375 P002.0789;07643 P002.0802;07891 P002.0791;10424 P002.0\
    803;10744 P002.0793;10438 P002.0804;10758 P002.0795;11493 P002.0805;11648 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01477 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1325755) 67108864, degreeTerms% "01477 1;0\
    1480 -1;05226 -1;05697 -1;06416 -1;06823 -1;08356 -1;08493 -1;09190 -1;09375 -1;09812 -1;1\
    0069 -1;10424 -1;10744 -1;11088 -1;11313 -1;11493 -1;11648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01480 P002.0776;05226 P002.0807;05697 P002.0784;06416 P002.0799;06823 P002.0785;08356 P002.080\
    8;08493 P002.0815;09190 P002.0801;09375 P002.0789;09812 P002.0809;10069 P002.0792;10424 P002.0\
    803;10744 P002.0793;11088 P002.0810;11313 P002.0796;11493 P002.0805;11648 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01477 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-236409) 8388608, degreeTerms% "01477 1;01479 -\
    1;05275 -1;05711 -1;06423 -1;06829 -1;08356 -1;08493 -1;09190 -1;09375 -1;09826 -1;10083 -1;10\
    438 -1;10758 -1;11088 -1;11313 -1;11493 -1;11648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01479 P002.0776;05275 P002.0816;05711 P002.0786;06423 P002.0800;06829 P002.0787;08356 P002.080\
    8;08493 P002.0815;09190 P002.0801;09375 P002.0789;09826 P002.0812;10083 P002.0794;10438 P002.0\
    804;10758 P002.0795;11088 P002.0810;11313 P002.0796;11493 P002.0805;11648 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02608
end
end

/- ENReplay.Batches.Degree.B0041 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows02624


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01477 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-526317) 33554432, degreeTerms% "01477 1;01478 -\
    1;07115 -1;07313 -1;07643 -1;07891 -1;09812 -1;10069 -1;10424 -1;10744 -1;09826 -1;10083 -1;10\
    438 -1;10758 -1;11088 -1;11313 -1;11493 -1;11648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01478 P002.0776;07115 P002.0811;07313 P002.0790;07643 P002.0802;07891 P002.0791;09812 P002.080\
    9;10069 P002.0792;10424 P002.0803;10744 P002.0793;09826 P002.0812;10083 P002.0794;10438 P002.0\
    804;10758 P002.0795;11088 P002.0810;11313 P002.0796;11493 P002.0805;11648 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04132 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-38939) 2097152, degreeTerms% "04132 1;0413\
    7 -1;16002 -1;16076 -1;16377 -1;16642 -1;16379 -1;16643 -1;17722 -1;17897 -1;16836 -2;1720\
    0 -2;18345 -2;18793 -2;18347 -2;18795 -2;19302 -2;19854 -2;19928 -1;19982 -1;20324 -1;2060\
    9 -1;20325 -1;20610 -1;20728 -1;20785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04137 P002.0782;16002 P005.1771;16076 P005.1772;16377 P005.1773;16642 P005.1774;16379 P005.177\
    5;16643 P005.1776;17722 P005.1833;17897 P005.1778;16836 P005.1779;17200 P005.1780;18345 P005.1\
    781;18793 P005.1782;18347 P005.1783;18795 P005.1784;19302 P005.1785;19854 P005.1786;16836 P005\
    .1787;17200 P005.1788;18345 P005.1789;18793 P005.1790;18347 P005.1791;18795 P005.1792;19302 P0\
    05.1793;19854 P005.1794;19928 P005.1795;19982 P005.1796;20324 P005.1797;20609 P005.1798;20325 \
    P005.1799;20610 P005.1800;20728 P005.1801;20785 P005.1802"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At0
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04132 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (340057) 16777216, degreeTerms% "04132 1;0413\
    6 -1;16047 -1;16076 -1;16580 -1;16642 -1;16581 -1;16643 -1;17868 -1;17897 -1;17137 -2;1720\
    0 -2;18737 -2;18793 -2;18739 -2;18795 -2;19803 -2;19854 -2;19954 -1;19982 -1;20551 -1;2060\
    9 -1;20552 -1;20610 -1;20758 -1;20785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04136 P002.0782;16047 P005.1803;16076 P005.1772;16580 P005.1804;16642 P005.1774;16581 P005.180\
    5;16643 P005.1776;17868 P005.1806;17897 P005.1778;17137 P005.1807;17200 P005.1780;18737 P005.1\
    808;18793 P005.1782;18739 P005.1809;18795 P005.1784;19803 P005.1810;19854 P005.1786;17137 P005\
    .1811;17200 P005.1788;18737 P005.1812;18793 P005.1790;18739 P005.1813;18795 P005.1792;19803 P0\
    05.1814;19854 P005.1794;19954 P005.1815;19982 P005.1796;20551 P005.1816;20609 P005.1798;20552 \
    P005.1817;20610 P005.1800;20758 P005.1818;20785 P005.1802"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At1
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04132 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (944595) 67108864, degreeTerms% "04132 1;0413\
    5 -1;16305 -1;16377 -1;16580 -1;16642 -1;17700 -1;17722 -1;17868 -1;17897 -1;18299 -2;1834\
    5 -2;18737 -2;18793 -2;19260 -2;19302 -2;19803 -2;19854 -2;20276 -1;20324 -1;20551 -1;2060\
    9 -1;20691 -1;20728 -1;20758 -1;20785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04135 P002.0782;16305 P005.1820;16377 P005.1773;16580 P005.1804;16642 P005.1774;17700 P005.182\
    1;17722 P005.1833;17868 P005.1806;17897 P005.1778;18299 P005.1822;18345 P005.1781;18737 P005.1\
    808;18793 P005.1782;19260 P005.1823;19302 P005.1785;19803 P005.1810;19854 P005.1786;18299 P005\
    .1824;18345 P005.1789;18737 P005.1812;18793 P005.1790;19260 P005.1825;19302 P005.1793;19803 P0\
    05.1814;19854 P005.1794;20276 P005.1826;20324 P005.1797;20551 P005.1816;20609 P005.1798;20691 \
    P005.1827;20728 P005.1801;20758 P005.1818;20785 P005.1802"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At2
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04132 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-509241) 67108864, degreeTerms% "04132 1;04134 -\
    1;16312 -1;16379 -1;16581 -1;16643 -1;17700 -1;17722 -1;17868 -1;17897 -1;18301 -2;18347 -2;18\
    739 -2;18795 -2;19260 -2;19302 -2;19803 -2;19854 -2;20277 -1;20325 -1;20552 -1;20610 -1;20691 \
    -1;20728 -1;20758 -1;20785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04134 P002.0782;16312 P005.1834;16379 P005.1775;16581 P005.1805;16643 P005.1776;17700 P005.182\
    1;17722 P005.1833;17868 P005.1806;17897 P005.1778;18301 P005.1830;18347 P005.1783;18739 P005.1\
    809;18795 P005.1784;19260 P005.1823;19302 P005.1785;19803 P005.1810;19854 P005.1786;18301 P005\
    .1835;18347 P005.1791;18739 P005.1813;18795 P005.1792;19260 P005.1825;19302 P005.1793;19803 P0\
    05.1814;19854 P005.1794;20277 P005.1832;20325 P005.1799;20552 P005.1817;20610 P005.1800;20691 \
    P005.1827;20728 P005.1801;20758 P005.1818;20785 P005.1802"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At3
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04132 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (454421) 67108864, degreeTerms% "04132 1;0413\
    3 -1;16793 -1;16836 -1;17137 -1;17200 -1;18299 -1;18345 -1;18737 -1;18793 -1;18301 -1;1834\
    7 -1;18739 -1;18795 -1;19260 -1;19302 -1;19803 -1;19854 -1;19906 -1;19928 -1;19954 -1;1998\
    2 -1;20276 -1;20324 -1;20551 -1;20609 -1;20277 -1;20325 -1;20552 -1;20610 -1;20691 -1;2072\
    8 -1;20758 -1;20785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04133 P005.1828;16793 P005.1829;16836 P005.1779;17137 P005.1807;17200 P005.1780;18299 P005.182\
    2;18345 P005.1781;18737 P005.1808;18793 P005.1782;18301 P005.1830;18347 P005.1783;18739 P005.1\
    809;18795 P005.1784;19260 P005.1823;19302 P005.1785;19803 P005.1810;19854 P005.1786;19906 P005\
    .1831;19928 P005.1795;19954 P005.1815;19982 P005.1796;20276 P005.1826;20324 P005.1797;20551 P0\
    05.1816;20609 P005.1798;20277 P005.1832;20325 P005.1799;20552 P005.1817;20610 P005.1800;20691 \
    P005.1827;20728 P005.1801;20758 P005.1818;20785 P005.1802"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At4
      witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (454421) 67108864, degreeTerms% "04132 1;0413\
    3 -1;16793 -1;16836 -1;17137 -1;17200 -1;18299 -1;18345 -1;18737 -1;18793 -1;18301 -1;1834\
    7 -1;18739 -1;18795 -1;19260 -1;19302 -1;19803 -1;19854 -1;19906 -1;19928 -1;19954 -1;1998\
    2 -1;20276 -1;20324 -1;20551 -1;20609 -1;20277 -1;20325 -1;20552 -1;20610 -1;20691 -1;2072\
    8 -1;20758 -1;20785 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01494 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1037433) 67108864, degreeTerms% "01494 1;01498 \
    -1;04143 -1;04387 -1;05718 -2;06835 -2;08499 -1;09381 -1;07307 -1;07884 -1;10076 -2;10751 -2;1\
    1319 -1;11654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01498 P002.0776;04143 P002.0782;04387 P002.0783;05718 P002.0784;06835 P002.0785;05718 P002.078\
    6;06835 P002.0787;08499 P002.0788;09381 P002.0789;07307 P002.0790;07884 P002.0791;10076 P002.0\
    792;10751 P002.0793;10076 P002.0794;10751 P002.0795;11319 P002.0796;11654 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01494 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-447257) 67108864, degreeTerms% "01494 1;01497 -\
    1;04271 -1;04387 -1;06430 -2;06835 -2;09196 -1;09381 -1;07636 -1;07884 -1;10431 -2;10751 -2;11\
    499 -1;11654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01497 P002.0776;04271 P002.0798;04387 P002.0783;06430 P002.0799;06835 P002.0785;06430 P002.080\
    0;06835 P002.0787;09196 P002.0801;09381 P002.0789;07636 P002.0802;07884 P002.0791;10431 P002.0\
    803;10751 P002.0793;10431 P002.0804;10751 P002.0795;11499 P002.0805;11654 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01494 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-544413) 33554432, degreeTerms% "01494 1;01496 -\
    1;05282 -1;05718 -1;06430 -1;06835 -1;08403 -1;08499 -1;09196 -1;09381 -1;09819 -1;10076 -1;10\
    431 -1;10751 -1;11094 -1;11319 -1;11499 -1;11654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01496 P002.0806;05282 P002.0807;05718 P002.0784;06430 P002.0799;06835 P002.0785;08403 P002.080\
    8;08499 P002.0788;09196 P002.0801;09381 P002.0789;09819 P002.0809;10076 P002.0792;10431 P002.0\
    803;10751 P002.0793;11094 P002.0810;11319 P002.0796;11499 P002.0805;11654 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-544413) 33554432, degreeTerms% "01494 1;01496 \
    -1;05282 -1;05718 -1;06430 -1;06835 -1;08403 -1;08499 -1;09196 -1;09381 -1;09819 -1;10076 -1;1\
    0431 -1;10751 -1;11094 -1;11319 -1;11499 -1;11654 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01494 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1104105) 67108864, degreeTerms% "01494 1;0\
    1495 -1;07108 -1;07307 -1;07636 -1;07884 -1;09819 -2;10076 -2;10431 -2;10751 -2;11094 -1;1\
    1319 -1;11499 -1;11654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01495 P002.0776;07108 P002.0811;07307 P002.0790;07636 P002.0802;07884 P002.0791;09819 P002.080\
    9;10076 P002.0792;10431 P002.0803;10751 P002.0793;09819 P002.0812;10076 P002.0794;10431 P002.0\
    804;10751 P002.0795;11094 P002.0810;11319 P002.0796;11499 P002.0805;11654 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04138 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2645279) 67108864, degreeTerms% "04138 1;0\
    4143 -1;16003 -1;16077 -1;16380 -2;16644 -2;17723 -1;17898 -1;16835 -1;17199 -1;18346 -2;1\
    8794 -2;19303 -1;19855 -1;16837 -1;17201 -1;18348 -2;18796 -2;19304 -1;19856 -1;19927 -1;1\
    9981 -1;20326 -2;20611 -2;20729 -1;20786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04143 P002.0782;16003 P005.1771;16077 P005.1772;16380 P005.1773;16644 P005.1774;16380 P005.177\
    5;16644 P005.1776;17723 P005.1777;17898 P005.1778;16835 P005.1779;17199 P005.1780;18346 P005.1\
    781;18794 P005.1782;18346 P005.1783;18794 P005.1784;19303 P005.1785;19855 P005.1786;16837 P005\
    .1787;17201 P005.1788;18348 P005.1789;18796 P005.1790;18348 P005.1791;18796 P005.1792;19304 P0\
    05.1793;19856 P005.1794;19927 P005.1795;19981 P005.1796;20326 P005.1797;20611 P005.1798;20326 \
    P005.1799;20611 P005.1800;20729 P005.1801;20786 P005.1802"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04138 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (39067) 33554432, degreeTerms% "04138 1;0414\
    2 -1;16048 -1;16077 -1;16582 -2;16644 -2;17869 -1;17898 -1;17136 -1;17199 -1;18738 -2;1879\
    4 -2;19804 -1;19855 -1;17138 -1;17201 -1;18740 -2;18796 -2;19805 -1;19856 -1;19953 -1;1998\
    1 -1;20553 -2;20611 -2;20759 -1;20786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04142 P002.0782;16048 P005.1803;16077 P005.1772;16582 P005.1804;16644 P005.1774;16582 P005.180\
    5;16644 P005.1776;17869 P005.1806;17898 P005.1778;17136 P005.1807;17199 P005.1780;18738 P005.1\
    808;18794 P005.1782;18738 P005.1809;18794 P005.1784;19804 P005.1810;19855 P005.1786;17138 P005\
    .1811;17201 P005.1788;18740 P005.1812;18796 P005.1790;18740 P005.1813;18796 P005.1792;19805 P0\
    05.1814;19856 P005.1794;19953 P005.1815;19981 P005.1796;20553 P005.1816;20611 P005.1798;20553 \
    P005.1817;20611 P005.1800;20759 P005.1818;20786 P005.1802"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04138 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (7929) 1048576, degreeTerms% "04138 1;04141 \
    -1;16313 -1;16380 -1;16582 -1;16644 -1;17707 -1;17723 -1;17869 -1;17898 -1;18300 -1;18346 \
    -1;18738 -1;18794 -1;19261 -1;19303 -1;19804 -1;19855 -1;18302 -1;18348 -1;18740 -1;18796 \
    -1;19262 -1;19304 -1;19805 -1;19856 -1;20278 -1;20326 -1;20553 -1;20611 -1;20692 -1;20729 \
    -1;20759 -1;20786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04141 P005.1819;16313 P005.1820;16380 P005.1773;16582 P005.1804;16644 P005.1774;17707 P005.182\
    1;17723 P005.1777;17869 P005.1806;17898 P005.1778;18300 P005.1822;18346 P005.1781;18738 P005.1\
    808;18794 P005.1782;19261 P005.1823;19303 P005.1785;19804 P005.1810;19855 P005.1786;18302 P005\
    .1824;18348 P005.1789;18740 P005.1812;18796 P005.1790;19262 P005.1825;19304 P005.1793;19805 P0\
    05.1814;19856 P005.1794;20278 P005.1826;20326 P005.1797;20553 P005.1816;20611 P005.1798;20692 \
    P005.1827;20729 P005.1801;20759 P005.1818;20786 P005.1802"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (7929) 1048576, degreeTerms% "04138 1;04141 \
    -1;16313 -1;16380 -1;16582 -1;16644 -1;17707 -1;17723 -1;17869 -1;17898 -1;18300 -1;18346 \
    -1;18738 -1;18794 -1;19261 -1;19303 -1;19804 -1;19855 -1;18302 -1;18348 -1;18740 -1;18796 \
    -1;19262 -1;19304 -1;19805 -1;19856 -1;20278 -1;20326 -1;20553 -1;20611 -1;20692 -1;20729 \
    -1;20759 -1;20786 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02640


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04138 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-696991) 67108864, degreeTerms% "04138 1;04140 -\
    1;16792 -1;16835 -1;17136 -1;17199 -1;18300 -2;18346 -2;18738 -2;18794 -2;19261 -1;19303 -1;19\
    804 -1;19855 -1;19905 -1;19927 -1;19953 -1;19981 -1;20278 -2;20326 -2;20553 -2;20611 -2;20692 \
    -1;20729 -1;20759 -1;20786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04140 P002.0782;16792 P005.1829;16835 P005.1779;17136 P005.1807;17199 P005.1780;18300 P005.182\
    2;18346 P005.1781;18738 P005.1808;18794 P005.1782;18300 P005.1830;18346 P005.1783;18738 P005.1\
    809;18794 P005.1784;19261 P005.1823;19303 P005.1785;19804 P005.1810;19855 P005.1786;19905 P005\
    .1831;19927 P005.1795;19953 P005.1815;19981 P005.1796;20278 P005.1826;20326 P005.1797;20553 P0\
    05.1816;20611 P005.1798;20278 P005.1832;20326 P005.1799;20553 P005.1817;20611 P005.1800;20692 \
    P005.1827;20729 P005.1801;20759 P005.1818;20786 P005.1802"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At4
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04138 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-965195) 67108864, degreeTerms% "04138 1;04139 -\
    1;16794 -1;16837 -1;17138 -1;17201 -1;18302 -2;18348 -2;18740 -2;18796 -2;19262 -1;19304 -1;19\
    805 -1;19856 -1;19905 -1;19927 -1;19953 -1;19981 -1;20278 -2;20326 -2;20553 -2;20611 -2;20692 \
    -1;20729 -1;20759 -1;20786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04139 P002.0782;16794 P005.1836;16837 P005.1787;17138 P005.1811;17201 P005.1788;18302 P005.182\
    4;18348 P005.1789;18740 P005.1812;18796 P005.1790;18302 P005.1835;18348 P005.1791;18740 P005.1\
    813;18796 P005.1792;19262 P005.1825;19304 P005.1793;19805 P005.1814;19856 P005.1794;19905 P005\
    .1831;19927 P005.1795;19953 P005.1815;19981 P005.1796;20278 P005.1826;20326 P005.1797;20553 P0\
    05.1816;20611 P005.1798;20278 P005.1832;20326 P005.1799;20553 P005.1817;20611 P005.1800;20692 \
    P005.1827;20729 P005.1801;20759 P005.1818;20786 P005.1802"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At5
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00556 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-219431) 33554432, degreeTerms% "00556 1;00559 -\
    1;01519 -1;01769 -1;02881 -1;03300 -1;02902 -1;03317 -1;03581 -1;03679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00559 P001.0478;01519 P002.0768;01769 P002.0769;02881 P002.0770;03300 P002.0771;02902 P002.077\
    2;03317 P002.0773;03581 P002.0774;03679 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00556 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-390083) 33554432, degreeTerms% "00556 1;00569 -\
    1;01476 -1;01769 -1;02813 -1;03300 -1;02854 -1;03317 -1;03553 -1;03679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00569 P001.0478;01476 P002.0776;01769 P002.0769;02813 P002.0817;03300 P002.0771;02854 P002.077\
    8;03317 P002.0773;03553 P002.0813;03679 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00556 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-848761) 67108864, degreeTerms% "00556 1;00558 -\
    1;02095 -1;02881 -1;02813 -1;03300 -1;03202 -1;03581 -1;03553 -1;03679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00558 P001.0478;02095 P002.0780;02813 P002.0817;02881 P002.0770;03300 P002.0771;03202 P002.078\
    1;03553 P002.0813;03581 P002.0774;03679 P002.0775"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00556 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2274567) 67108864, degreeTerms% "00556 1;00557 \
    -1;02227 -1;02902 -1;02854 -1;03317 -1;03202 -1;03581 -1;03553 -1;03679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00557 P001.0478;02227 P002.0814;02854 P002.0778;02902 P002.0772;03317 P002.0773;03202 P002.078\
    1;03553 P002.0813;03581 P002.0774;03679 P002.0775"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01514 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-399549) 33554432, degreeTerms% "01514 1;01519 -\
    1;04149 -1;04393 -1;05725 -1;06842 -1;05732 -1;06848 -1;08506 -1;09394 -1;07319 -1;07904 -1;10\
    090 -1;10772 -1;10097 -1;10779 -1;11339 -1;11679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01519 P002.0776;04149 P002.0782;04393 P002.0783;05725 P002.0784;06842 P002.0785;05732 P002.078\
    6;06848 P002.0787;08506 P002.0788;09394 P002.0789;07319 P002.0790;07904 P002.0791;10090 P002.0\
    792;10772 P002.0793;10097 P002.0794;10779 P002.0795;11339 P002.0796;11679 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01514 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-593151) 67108864, degreeTerms% "01514 1;01518 -\
    1;04264 -1;04393 -1;06437 -1;06842 -1;06451 -1;06848 -1;09209 -1;09394 -1;07642 -1;07904 -1;10\
    452 -1;10772 -1;10459 -1;10779 -1;11524 -1;11679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01518 P002.0776;04264 P002.0818;04393 P002.0783;06437 P002.0799;06842 P002.0785;06451 P002.080\
    0;06848 P002.0787;09209 P002.0801;09394 P002.0789;07642 P002.0819;07904 P002.0791;10452 P002.0\
    803;10772 P002.0793;10459 P002.0804;10779 P002.0795;11524 P002.0805;11679 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01514 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-122229) 8388608, degreeTerms% "01514 1;0151\
    7 -1;05289 -1;05725 -1;06437 -1;06842 -1;08410 -1;08506 -1;09209 -1;09394 -1;09833 -1;1009\
    0 -1;10452 -1;10772 -1;11114 -1;11339 -1;11524 -1;11679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01517 P002.0776;05289 P002.0807;05725 P002.0784;06437 P002.0799;06842 P002.0785;08410 P002.080\
    8;08506 P002.0788;09209 P002.0801;09394 P002.0789;09833 P002.0809;10090 P002.0792;10452 P002.0\
    803;10772 P002.0793;11114 P002.0810;11339 P002.0796;11524 P002.0805;11679 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01514 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-342851) 33554432, degreeTerms% "01514 1;01516 -\
    1;05303 -1;05732 -1;06451 -1;06848 -1;08410 -1;08506 -1;09209 -1;09394 -1;09840 -1;10097 -1;10\
    459 -1;10779 -1;11114 -1;11339 -1;11524 -1;11679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01516 P002.0776;05303 P002.0816;05732 P002.0786;06451 P002.0800;06848 P002.0787;08410 P002.080\
    8;08506 P002.0788;09209 P002.0801;09394 P002.0789;09840 P002.0812;10097 P002.0794;10459 P002.0\
    804;10779 P002.0795;11114 P002.0810;11339 P002.0796;11524 P002.0805;11679 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01514 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-593251) 67108864, degreeTerms% "01514 1;01515 \
    -1;07122 -1;07319 -1;07642 -1;07904 -1;09833 -1;10090 -1;10452 -1;10772 -1;09840 -1;10097 -1;1\
    0459 -1;10779 -1;11114 -1;11339 -1;11524 -1;11679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01515 P002.0776;07122 P002.0811;07319 P002.0790;07642 P002.0819;07904 P002.0791;09833 P002.080\
    9;10090 P002.0792;10452 P002.0803;10772 P002.0793;09840 P002.0812;10097 P002.0794;10459 P002.0\
    804;10779 P002.0795;11114 P002.0810;11339 P002.0796;11524 P002.0805;11679 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (620709) 67108864, degreeTerms% "04144 1;04149 -\
    1;16004 -1;16078 -1;16381 -1;16645 -1;16382 -1;16646 -1;17724 -1;17900 -1;16838 -2;17203 -2;18\
    349 -2;18798 -2;18350 -2;18799 -2;19307 -2;19860 -2;19929 -1;19984 -1;20329 -1;20615 -1;20330 \
    -1;20616 -1;20732 -1;20790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04149 P002.0782;16004 P005.1771;16078 P005.1772;16381 P005.1773;16645 P005.1774;16382 P005.177\
    5;16646 P005.1776;17724 P005.1777;17900 P005.1778;16838 P005.1779;17203 P005.1780;18349 P005.1\
    781;18798 P005.1782;18350 P005.1783;18799 P005.1784;19307 P005.1785;19860 P005.1786;16838 P005\
    .1787;17203 P005.1788;18349 P005.1789;18798 P005.1790;18350 P005.1791;18799 P005.1792;19307 P0\
    05.1793;19860 P005.1794;19929 P005.1795;19984 P005.1796;20329 P005.1797;20615 P005.1798;20330 \
    P005.1799;20616 P005.1800;20732 P005.1801;20790 P005.1802"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (394183) 67108864, degreeTerms% "04144 1;04148 -\
    1;16049 -1;16078 -1;16583 -1;16645 -1;16585 -1;16646 -1;17871 -1;17900 -1;17140 -2;17203 -2;18\
    742 -2;18798 -2;18743 -2;18799 -2;19809 -2;19860 -2;19956 -1;19984 -1;20557 -1;20615 -1;20558 \
    -1;20616 -1;20763 -1;20790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04148 P002.0782;16049 P005.1803;16078 P005.1772;16583 P005.1804;16645 P005.1774;16585 P005.180\
    5;16646 P005.1776;17871 P005.1806;17900 P005.1778;17140 P005.1807;17203 P005.1780;18742 P005.1\
    808;18798 P005.1782;18743 P005.1809;18799 P005.1784;19809 P005.1810;19860 P005.1786;17140 P005\
    .1811;17203 P005.1788;18742 P005.1812;18798 P005.1790;18743 P005.1813;18799 P005.1792;19809 P0\
    05.1814;19860 P005.1794;19956 P005.1815;19984 P005.1796;20557 P005.1816;20615 P005.1798;20558 \
    P005.1817;20616 P005.1800;20763 P005.1818;20790 P005.1802"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-498775) 67108864, degreeTerms% "04144 1;04147 \
    -1;16314 -1;16381 -1;16583 -1;16645 -1;17708 -1;17724 -1;17871 -1;17900 -1;18303 -2;18349 -2;1\
    8742 -2;18798 -2;19265 -2;19307 -2;19809 -2;19860 -2;20281 -1;20329 -1;20557 -1;20615 -1;2069\
    5 -1;20732 -1;20763 -1;20790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04147 P002.0782;16314 P005.1820;16381 P005.1773;16583 P005.1804;16645 P005.1774;17708 P005.182\
    1;17724 P005.1777;17871 P005.1806;17900 P005.1778;18303 P005.1822;18349 P005.1781;18742 P005.1\
    808;18798 P005.1782;19265 P005.1823;19307 P005.1785;19809 P005.1810;19860 P005.1786;18303 P005\
    .1824;18349 P005.1789;18742 P005.1812;18798 P005.1790;19265 P005.1825;19307 P005.1793;19809 P0\
    05.1814;19860 P005.1794;20281 P005.1826;20329 P005.1797;20557 P005.1816;20615 P005.1798;20695 \
    P005.1827;20732 P005.1801;20763 P005.1818;20790 P005.1802"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (431531) 67108864, degreeTerms% "04144 1;04146 -\
    1;16316 -1;16382 -1;16585 -1;16646 -1;17708 -1;17724 -1;17871 -1;17900 -1;18304 -2;18350 -2;18\
    743 -2;18799 -2;19265 -2;19307 -2;19809 -2;19860 -2;20282 -1;20330 -1;20558 -1;20616 -1;20695 \
    -1;20732 -1;20763 -1;20790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04146 P002.0782;16316 P005.1834;16382 P005.1775;16585 P005.1805;16646 P005.1776;17708 P005.182\
    1;17724 P005.1777;17871 P005.1806;17900 P005.1778;18304 P005.1830;18350 P005.1783;18743 P005.1\
    809;18799 P005.1784;19265 P005.1823;19307 P005.1785;19809 P005.1810;19860 P005.1786;18304 P005\
    .1835;18350 P005.1791;18743 P005.1813;18799 P005.1792;19265 P005.1825;19307 P005.1793;19809 P0\
    05.1814;19860 P005.1794;20282 P005.1832;20330 P005.1799;20558 P005.1817;20616 P005.1800;20695 \
    P005.1827;20732 P005.1801;20763 P005.1818;20790 P005.1802"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-12191) 8388608, degreeTerms% "04144 1;0414\
    5 -1;16795 -1;16838 -1;17140 -1;17203 -1;18303 -1;18349 -1;18742 -1;18798 -1;18304 -1;1835\
    0 -1;18743 -1;18799 -1;19265 -1;19307 -1;19809 -1;19860 -1;19907 -1;19929 -1;19956 -1;1998\
    4 -1;20281 -1;20329 -1;20557 -1;20615 -1;20282 -1;20330 -1;20558 -1;20616 -1;20695 -1;2073\
    2 -1;20763 -1;20790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04145 P005.1828;16795 P005.1829;16838 P005.1779;17140 P005.1807;17203 P005.1780;18303 P005.182\
    2;18349 P005.1781;18742 P005.1808;18798 P005.1782;18304 P005.1830;18350 P005.1783;18743 P005.1\
    809;18799 P005.1784;19265 P005.1823;19307 P005.1785;19809 P005.1810;19860 P005.1786;19907 P005\
    .1831;19929 P005.1795;19956 P005.1815;19984 P005.1796;20281 P005.1826;20329 P005.1797;20557 P0\
    05.1816;20615 P005.1798;20282 P005.1832;20330 P005.1799;20558 P005.1817;20616 P005.1800;20695 \
    P005.1827;20732 P005.1801;20763 P005.1818;20790 P005.1802"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02656


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-12191) 8388608, degreeTerms% "04144 1;0414\
    5 -1;16795 -1;16838 -1;17140 -1;17203 -1;18303 -1;18349 -1;18742 -1;18798 -1;18304 -1;1835\
    0 -1;18743 -1;18799 -1;19265 -1;19307 -1;19809 -1;19860 -1;19907 -1;19929 -1;19956 -1;1998\
    4 -1;20281 -1;20329 -1;20557 -1;20615 -1;20282 -1;20330 -1;20558 -1;20616 -1;20695 -1;2073\
    2 -1;20763 -1;20790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04145 P005.1828;16795 P005.1829;16838 P005.1779;17140 P005.1807;17203 P005.1780;18303 P005.182\
    2;18349 P005.1781;18742 P005.1808;18798 P005.1782;18304 P005.1830;18350 P005.1783;18743 P005.1\
    809;18799 P005.1784;19265 P005.1823;19307 P005.1785;19809 P005.1810;19860 P005.1786;19907 P005\
    .1831;19929 P005.1795;19956 P005.1815;19984 P005.1796;20281 P005.1826;20329 P005.1797;20557 P0\
    05.1816;20615 P005.1798;20282 P005.1832;20330 P005.1799;20558 P005.1817;20616 P005.1800;20695 \
    P005.1827;20732 P005.1801;20763 P005.1818;20790 P005.1802"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At4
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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00605 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-518813) 67108864, degreeTerms% "00605 1;00609 -\
    1;01540 -1;01790 -1;02805 -1;03355 -1;02944 -1;03479 -1;03535 -1;03717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00609 P001.0478;01540 P002.0776;01790 P002.0769;02805 P002.0817;03355 P002.0771;02944 P002.082\
    0;03479 P002.0773;03535 P002.0813;03717 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00605 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1698329) 67108864, degreeTerms% "00605 1;00608 \
    -1;01671 -1;01790 -1;03028 -1;03355 -1;03069 -1;03479 -1;03608 -1;03717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00608 P001.0478;01671 P002.0768;01790 P002.0769;03028 P002.0821;03355 P002.0771;03069 P002.077\
    2;03479 P002.0773;03608 P002.0822;03717 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00605 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1996137) 33554432, degreeTerms% "00605 1;00607 \
    -1;02042 -1;02805 -1;03028 -1;03355 -1;03098 -1;03535 -1;03608 -1;03717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00607 P001.0478;02042 P002.0780;02805 P002.0817;03028 P002.0821;03355 P002.0771;03098 P002.078\
    1;03535 P002.0813;03608 P002.0822;03717 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00605 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1910145) 67108864, degreeTerms% "00605 1;00606 \
    -1;02253 -1;02944 -1;03069 -1;03479 -1;03098 -1;03535 -1;03608 -1;03717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00606 P001.0478;02253 P002.0814;02944 P002.0820;03069 P002.0772;03479 P002.0773;03098 P002.078\
    1;03535 P002.0813;03608 P002.0822;03717 P002.0775"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01535 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (245147) 67108864, degreeTerms% "01535 1;0154\
    0 -1;04155 -1;04399 -1;05692 -1;06861 -1;05746 -1;06915 -1;08483 -1;09407 -1;07361 -1;0798\
    7 -1;10116 -1;10798 -1;10144 -1;10831 -1;11346 -1;11686 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01540 P002.0776;04155 P002.0782;04399 P002.0783;05692 P002.0823;06861 P002.0785;05746 P002.082\
    4;06915 P002.0787;08483 P002.0815;09407 P002.0789;07361 P002.0790;07987 P002.0791;10116 P002.0\
    792;10798 P002.0793;10144 P002.0825;10831 P002.0826;11346 P002.0796;11686 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01535 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (130055) 67108864, degreeTerms% "01535 1;0153\
    9 -1;04278 -1;04399 -1;06465 -1;06861 -1;06514 -1;06915 -1;09223 -1;09407 -1;07684 -1;0798\
    7 -1;10480 -1;10798 -1;10585 -1;10831 -1;11531 -1;11686 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01539 P002.0776;04278 P002.0798;04399 P002.0783;06465 P002.0799;06861 P002.0785;06514 P002.080\
    0;06915 P002.0787;09223 P002.0801;09407 P002.0789;07684 P002.0802;07987 P002.0791;10480 P002.0\
    803;10798 P002.0793;10585 P002.0804;10831 P002.0826;11531 P002.0805;11686 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01535 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-249069) 67108864, degreeTerms% "01535 1;01538 -\
    1;05219 -1;05692 -1;06465 -1;06861 -1;08343 -1;08483 -1;09223 -1;09407 -1;09861 -1;10116 -1;10\
    480 -1;10798 -1;11121 -1;11346 -1;11531 -1;11686 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01538 P002.0776;05219 P002.0807;05692 P002.0823;06465 P002.0799;06861 P002.0785;08343 P002.080\
    8;08483 P002.0815;09223 P002.0801;09407 P002.0789;09861 P002.0809;10116 P002.0792;10480 P002.0\
    803;10798 P002.0793;11121 P002.0810;11346 P002.0796;11531 P002.0805;11686 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01535 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-637375) 33554432, degreeTerms% "01535 1;01537 -\
    1;05310 -1;05746 -1;06514 -1;06915 -1;08343 -1;08483 -1;09223 -1;09407 -1;09952 -1;10144 -1;10\
    585 -1;10831 -1;11121 -1;11346 -1;11531 -1;11686 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01537 P002.0776;05310 P002.0816;05746 P002.0824;06514 P002.0800;06915 P002.0787;08343 P002.080\
    8;08483 P002.0815;09223 P002.0801;09407 P002.0789;09952 P002.0812;10144 P002.0825;10585 P002.0\
    804;10831 P002.0826;11121 P002.0810;11346 P002.0796;11531 P002.0805;11686 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01535 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1555691) 67108864, degreeTerms% "01535 1;01536 \
    -1;07161 -1;07361 -1;07684 -1;07987 -1;09861 -1;10116 -1;10480 -1;10798 -1;09952 -1;10144 -1;1\
    0585 -1;10831 -1;11121 -1;11346 -1;11531 -1;11686 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01536 P002.0776;07161 P002.0811;07361 P002.0790;07684 P002.0802;07987 P002.0791;09861 P002.080\
    9;10116 P002.0792;10480 P002.0803;10798 P002.0793;09952 P002.0812;10144 P002.0825;10585 P002.0\
    804;10831 P002.0826;11121 P002.0810;11346 P002.0796;11531 P002.0805;11686 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04150 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (343235) 67108864, degreeTerms% "04150 1;04155 -\
    1;16005 -1;16079 -1;16376 -1;16648 -1;16384 -1;16656 -1;17720 -1;17902 -1;16846 -2;17218 -2;18\
    353 -2;18802 -2;18358 -2;18808 -2;19308 -2;19861 -2;19931 -1;19986 -1;20331 -1;20617 -1;20338 \
    -1;20625 -1;20733 -1;20791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04155 P002.0782;16005 P005.1771;16079 P005.1772;16376 P005.1837;16648 P005.1774;16384 P005.183\
    8;16656 P005.1776;17720 P005.1833;17902 P005.1778;16846 P005.1779;17218 P005.1780;18353 P005.1\
    781;18802 P005.1782;18358 P005.1839;18808 P005.1840;19308 P005.1785;19861 P005.1786;16846 P005\
    .1787;17218 P005.1788;18353 P005.1789;18802 P005.1790;18358 P005.1841;18808 P005.1842;19308 P0\
    05.1793;19861 P005.1794;19931 P005.1843;19986 P005.1844;20331 P005.1797;20617 P005.1798;20338 \
    P005.1799;20625 P005.1800;20733 P005.1801;20791 P005.1802"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04150 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-789613) 67108864, degreeTerms% "04150 1;04154 \
    -1;16051 -1;16079 -1;16587 -1;16648 -1;16594 -1;16656 -1;17873 -1;17902 -1;17148 -2;17218 -2;1\
    8746 -2;18802 -2;18763 -2;18808 -2;19810 -2;19861 -2;19965 -1;19986 -1;20559 -1;20617 -1;2056\
    7 -1;20625 -1;20764 -1;20791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04154 P002.0782;16051 P005.1803;16079 P005.1772;16587 P005.1804;16648 P005.1774;16594 P005.180\
    5;16656 P005.1776;17873 P005.1806;17902 P005.1778;17148 P005.1807;17218 P005.1780;18746 P005.1\
    808;18802 P005.1782;18763 P005.1809;18808 P005.1840;19810 P005.1810;19861 P005.1786;17148 P005\
    .1811;17218 P005.1788;18746 P005.1812;18802 P005.1790;18763 P005.1813;18808 P005.1842;19810 P0\
    05.1814;19861 P005.1794;19965 P005.1815;19986 P005.1844;20559 P005.1816;20617 P005.1798;20567 \
    P005.1817;20625 P005.1800;20764 P005.1818;20791 P005.1802"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04150 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1069963) 67108864, degreeTerms% "04150 1;0\
    4153 -1;16304 -1;16376 -1;16587 -1;16648 -1;17698 -1;17720 -1;17873 -1;17902 -1;18307 -2;1\
    8353 -2;18746 -2;18802 -2;19266 -2;19308 -2;19810 -2;19861 -2;20283 -1;20331 -1;20559 -1;2\
    0617 -1;20696 -1;20733 -1;20764 -1;20791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04153 P002.0782;16304 P005.1820;16376 P005.1837;16587 P005.1804;16648 P005.1774;17698 P005.182\
    1;17720 P005.1833;17873 P005.1806;17902 P005.1778;18307 P005.1822;18353 P005.1781;18746 P005.1\
    808;18802 P005.1782;19266 P005.1823;19308 P005.1785;19810 P005.1810;19861 P005.1786;18307 P005\
    .1824;18353 P005.1789;18746 P005.1812;18802 P005.1790;19266 P005.1825;19308 P005.1793;19810 P0\
    05.1814;19861 P005.1794;20283 P005.1826;20331 P005.1797;20559 P005.1816;20617 P005.1798;20696 \
    P005.1827;20733 P005.1801;20764 P005.1818;20791 P005.1802"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04150 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-233339) 67108864, degreeTerms% "04150 1;04152 \
    -1;16317 -1;16384 -1;16594 -1;16656 -1;17698 -1;17720 -1;17873 -1;17902 -1;18322 -2;18358 -2;1\
    8763 -2;18808 -2;19266 -2;19308 -2;19810 -2;19861 -2;20290 -1;20338 -1;20567 -1;20625 -1;2069\
    6 -1;20733 -1;20764 -1;20791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04152 P002.0782;16317 P005.1834;16384 P005.1838;16594 P005.1805;16656 P005.1776;17698 P005.182\
    1;17720 P005.1833;17873 P005.1806;17902 P005.1778;18322 P005.1830;18358 P005.1839;18763 P005.1\
    809;18808 P005.1840;19266 P005.1823;19308 P005.1785;19810 P005.1810;19861 P005.1786;18322 P005\
    .1835;18358 P005.1841;18763 P005.1813;18808 P005.1842;19266 P005.1825;19308 P005.1793;19810 P0\
    05.1814;19861 P005.1794;20290 P005.1832;20338 P005.1799;20567 P005.1817;20625 P005.1800;20696 \
    P005.1827;20733 P005.1801;20764 P005.1818;20791 P005.1802"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04150 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (692757) 67108864, degreeTerms% "04150 1;04151 -\
    1;16802 -1;16846 -1;17148 -1;17218 -1;18307 -1;18353 -1;18746 -1;18802 -1;18322 -1;18358 -1;18\
    763 -1;18808 -1;19266 -1;19308 -1;19810 -1;19861 -1;19915 -1;19931 -1;19965 -1;19986 -1;20283 \
    -1;20331 -1;20559 -1;20617 -1;20290 -1;20338 -1;20567 -1;20625 -1;20696 -1;20733 -1;20764 -1;2\
    0791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04151 P005.1828;16802 P005.1829;16846 P005.1779;17148 P005.1807;17218 P005.1780;18307 P005.182\
    2;18353 P005.1781;18746 P005.1808;18802 P005.1782;18322 P005.1830;18358 P005.1839;18763 P005.1\
    809;18808 P005.1840;19266 P005.1823;19308 P005.1785;19810 P005.1810;19861 P005.1786;19915 P005\
    .1831;19931 P005.1843;19965 P005.1815;19986 P005.1844;20283 P005.1826;20331 P005.1797;20559 P0\
    05.1816;20617 P005.1798;20290 P005.1832;20338 P005.1799;20567 P005.1817;20625 P005.1800;20696 \
    P005.1827;20733 P005.1801;20764 P005.1818;20791 P005.1802"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (692757) 67108864, degreeTerms% "04150 1;04151 -\
    1;16802 -1;16846 -1;17148 -1;17218 -1;18307 -1;18353 -1;18746 -1;18802 -1;18322 -1;18358 -1;18\
    763 -1;18808 -1;19266 -1;19308 -1;19810 -1;19861 -1;19915 -1;19931 -1;19965 -1;19986 -1;20283 \
    -1;20331 -1;20559 -1;20617 -1;20290 -1;20338 -1;20567 -1;20625 -1;20696 -1;20733 -1;20764 -1;2\
    0791 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02672


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00630 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2689067) 33554432, degreeTerms% "00630 1;00633 \
    -1;01556 -1;01806 -1;02839 -2;03392 -2;03547 -1;03729 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00633 P001.0478;01556 P002.0776;01806 P002.0769;02839 P002.0817;03392 P002.0771;02839 P002.082\
    0;03392 P002.0773;03547 P002.0813;03729 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00630 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4969211) 67108864, degreeTerms% "00630 1;00632 \
    -1;01688 -1;01806 -1;03048 -2;03392 -2;03626 -1;03729 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00632 P001.0478;01688 P002.0768;01806 P002.0769;03048 P002.0770;03392 P002.0771;03048 P002.077\
    2;03392 P002.0773;03626 P002.0774;03729 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00630 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3474935) 67108864, degreeTerms% "00630 1;00631 \
    -1;02121 -1;02839 -1;03048 -1;03392 -1;03156 -1;03547 -1;03626 -1;03729 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00631 P001.0604;02121 P002.0780;02839 P002.0817;03048 P002.0770;03392 P002.0771;03156 P002.078\
    1;03547 P002.0813;03626 P002.0774;03729 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3474935) 67108864, degreeTerms% "00630 1;00631 \
    -1;02121 -1;02839 -1;03048 -1;03392 -1;03156 -1;03547 -1;03626 -1;03729 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01552 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1233) 524288, degreeTerms% "01552 1;01556 -1;041\
    60 -1;04405 -1;05704 -2;06874 -2;08488 -1;09412 -1;07366 -1;07993 -1;10123 -2;10805 -2;11352 -\
    1;11692 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01556 P002.0776;04160 P002.0782;04405 P002.0783;05704 P002.0823;06874 P002.0785;05704 P002.082\
    4;06874 P002.0787;08488 P002.0815;09412 P002.0789;07366 P002.0790;07993 P002.0791;10123 P002.0\
    827;10805 P002.0828;10123 P002.0825;10805 P002.0826;11352 P002.0796;11692 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01552 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (337927) 67108864, degreeTerms% "01552 1;0155\
    5 -1;04284 -1;04405 -1;06472 -2;06874 -2;09229 -1;09412 -1;07690 -1;07993 -1;10494 -2;1080\
    5 -2;11537 -1;11692 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01555 P002.0776;04284 P002.0798;04405 P002.0783;06472 P002.0799;06874 P002.0785;06472 P002.080\
    0;06874 P002.0787;09229 P002.0801;09412 P002.0789;07690 P002.0802;07993 P002.0791;10494 P002.0\
    803;10805 P002.0828;10494 P002.0804;10805 P002.0826;11537 P002.0805;11692 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01552 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-67451) 8388608, degreeTerms% "01552 1;01554 -1;\
    05233 -1;05704 -1;06472 -1;06874 -1;08349 -1;08488 -1;09229 -1;09412 -1;09875 -1;10123 -1;1049\
    4 -1;10805 -1;11127 -1;11352 -1;11537 -1;11692 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01554 P002.0806;05233 P002.0807;05704 P002.0823;06472 P002.0799;06874 P002.0785;08349 P002.080\
    8;08488 P002.0815;09229 P002.0801;09412 P002.0789;09875 P002.0809;10123 P002.0827;10494 P002.0\
    803;10805 P002.0828;11127 P002.0810;11352 P002.0796;11537 P002.0805;11692 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-67451) 8388608, degreeTerms% "01552 1;01554 -1;\
    05233 -1;05704 -1;06472 -1;06874 -1;08349 -1;08488 -1;09229 -1;09412 -1;09875 -1;10123 -1;1049\
    4 -1;10805 -1;11127 -1;11352 -1;11537 -1;11692 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01552 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-619859) 33554432, degreeTerms% "01552 1;01553 -\
    1;07167 -1;07366 -1;07690 -1;07993 -1;09875 -2;10123 -2;10494 -2;10805 -2;11127 -1;11352 -1;11\
    537 -1;11692 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01553 P002.0776;07167 P002.0811;07366 P002.0790;07690 P002.0802;07993 P002.0791;09875 P002.080\
    9;10123 P002.0827;10494 P002.0803;10805 P002.0828;09875 P002.0812;10123 P002.0825;10494 P002.0\
    804;10805 P002.0826;11127 P002.0810;11352 P002.0796;11537 P002.0805;11692 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04156 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1558713) 67108864, degreeTerms% "04156 1;04160 \
    -1;16006 -1;16080 -1;16378 -2;16650 -2;17721 -1;17903 -1;16847 -2;17219 -2;18354 -4;18803 -4;1\
    9309 -2;19862 -2;19932 -1;19987 -1;20332 -2;20618 -2;20734 -1;20792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04160 P002.0782;16006 P005.1771;16080 P005.1772;16378 P005.1837;16650 P005.1774;16378 P005.183\
    8;16650 P005.1776;17721 P005.1833;17903 P005.1778;16847 P005.1779;17219 P005.1780;18354 P005.1\
    845;18803 P005.1846;18354 P005.1839;18803 P005.1840;19309 P005.1785;19862 P005.1786;16847 P005\
    .1787;17219 P005.1788;18354 P005.1847;18803 P005.1848;18354 P005.1841;18803 P005.1842;19309 P0\
    05.1793;19862 P005.1794;19932 P005.1843;19987 P005.1844;20332 P005.1797;20618 P005.1798;20332 \
    P005.1799;20618 P005.1800;20734 P005.1801;20792 P005.1802"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At0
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04156 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (20191) 33554432, degreeTerms% "04156 1;0415\
    9 -1;16052 -1;16080 -1;16588 -2;16650 -2;17874 -1;17903 -1;17149 -2;17219 -2;18748 -4;1880\
    3 -4;19811 -2;19862 -2;19966 -1;19987 -1;20560 -2;20618 -2;20765 -1;20792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04159 P002.0782;16052 P005.1803;16080 P005.1772;16588 P005.1804;16650 P005.1774;16588 P005.180\
    5;16650 P005.1776;17874 P005.1806;17903 P005.1778;17149 P005.1807;17219 P005.1780;18748 P005.1\
    808;18803 P005.1846;18748 P005.1809;18803 P005.1840;19811 P005.1810;19862 P005.1786;17149 P005\
    .1811;17219 P005.1788;18748 P005.1812;18803 P005.1848;18748 P005.1813;18803 P005.1842;19811 P0\
    05.1814;19862 P005.1794;19966 P005.1815;19987 P005.1844;20560 P005.1816;20618 P005.1798;20560 \
    P005.1817;20618 P005.1800;20765 P005.1818;20792 P005.1802"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04156 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (200467) 33554432, degreeTerms% "04156 1;04158 -\
    1;16306 -1;16378 -1;16588 -1;16650 -1;17699 -1;17721 -1;17874 -1;17903 -1;18309 -2;18354 -2;18\
    748 -2;18803 -2;19267 -2;19309 -2;19811 -2;19862 -2;20284 -1;20332 -1;20560 -1;20618 -1;20697 \
    -1;20734 -1;20765 -1;20792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04158 P005.1819;16306 P005.1820;16378 P005.1837;16588 P005.1804;16650 P005.1774;17699 P005.182\
    1;17721 P005.1833;17874 P005.1806;17903 P005.1778;18309 P005.1822;18354 P005.1845;18748 P005.1\
    808;18803 P005.1846;19267 P005.1823;19309 P005.1785;19811 P005.1810;19862 P005.1786;18309 P005\
    .1824;18354 P005.1847;18748 P005.1812;18803 P005.1848;19267 P005.1825;19309 P005.1793;19811 P0\
    05.1814;19862 P005.1794;20284 P005.1826;20332 P005.1797;20560 P005.1816;20618 P005.1798;20697 \
    P005.1827;20734 P005.1801;20765 P005.1818;20792 P005.1802"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (200467) 33554432, degreeTerms% "04156 1;04158 -\
    1;16306 -1;16378 -1;16588 -1;16650 -1;17699 -1;17721 -1;17874 -1;17903 -1;18309 -2;18354 -2;18\
    748 -2;18803 -2;19267 -2;19309 -2;19811 -2;19862 -2;20284 -1;20332 -1;20560 -1;20618 -1;20697 \
    -1;20734 -1;20765 -1;20792 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04156 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-524245) 33554432, degreeTerms% "04156 1;04157 \
    -1;16803 -1;16847 -1;17149 -1;17219 -1;18309 -2;18354 -2;18748 -2;18803 -2;19267 -1;19309 -1;1\
    9811 -1;19862 -1;19916 -1;19932 -1;19966 -1;19987 -1;20284 -2;20332 -2;20560 -2;20618 -2;2069\
    7 -1;20734 -1;20765 -1;20792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04157 P005.1828;16803 P005.1829;16847 P005.1779;17149 P005.1807;17219 P005.1780;18309 P005.182\
    2;18354 P005.1845;18748 P005.1808;18803 P005.1846;18309 P005.1830;18354 P005.1839;18748 P005.1\
    809;18803 P005.1840;19267 P005.1823;19309 P005.1785;19811 P005.1810;19862 P005.1786;19916 P005\
    .1831;19932 P005.1843;19966 P005.1815;19987 P005.1844;20284 P005.1826;20332 P005.1797;20560 P0\
    05.1816;20618 P005.1798;20284 P005.1832;20332 P005.1799;20560 P005.1817;20618 P005.1800;20697 \
    P005.1827;20734 P005.1801;20765 P005.1818;20792 P005.1802"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-524245) 33554432, degreeTerms% "04156 1;04157 \
    -1;16803 -1;16847 -1;17149 -1;17219 -1;18309 -2;18354 -2;18748 -2;18803 -2;19267 -1;19309 -1;1\
    9811 -1;19862 -1;19916 -1;19932 -1;19966 -1;19987 -1;20284 -2;20332 -2;20560 -2;20618 -2;2069\
    7 -1;20734 -1;20765 -1;20792 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01572 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1288003) 67108864, degreeTerms% "01572 1;0\
    1577 -1;04167 -1;04411 -1;05718 -1;06881 -1;05758 -1;06921 -1;08499 -1;09418 -1;07342 -1;0\
    7961 -1;10123 -1;10805 -1;10149 -1;10836 -1;11359 -1;11699 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01577 P002.0776;04167 P002.0782;04411 P002.0783;05718 P002.0823;06881 P002.0785;05758 P002.082\
    4;06921 P002.0787;08499 P002.0815;09418 P002.0789;07342 P002.0790;07961 P002.0791;10123 P002.0\
    792;10805 P002.0793;10149 P002.0794;10836 P002.0795;11359 P002.0796;11699 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02672
end
end
end

/- ENReplay.Batches.Degree.B0042 -/
section
/- ENReplay.Batches.Degree.B0042 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows02688


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01572 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (152683) 67108864, degreeTerms% "01572 1;0157\
    6 -1;04291 -1;04411 -1;06479 -1;06881 -1;06521 -1;06921 -1;09236 -1;09418 -1;07660 -1;0796\
    1 -1;10487 -1;10805 -1;10543 -1;10836 -1;11544 -1;11699 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01576 P002.0776;04291 P002.0798;04411 P002.0783;06479 P002.0799;06881 P002.0785;06521 P002.080\
    0;06921 P002.0787;09236 P002.0801;09418 P002.0789;07660 P002.0802;07961 P002.0791;10487 P002.0\
    803;10805 P002.0793;10543 P002.0804;10836 P002.0795;11544 P002.0805;11699 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01572 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-86631) 16777216, degreeTerms% "01572 1;0157\
    5 -1;05240 -1;05718 -1;06479 -1;06881 -1;08363 -1;08499 -1;09236 -1;09418 -1;09868 -1;1012\
    3 -1;10487 -1;10805 -1;11134 -1;11359 -1;11544 -1;11699 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01575 P002.0776;05240 P002.0807;05718 P002.0823;06479 P002.0799;06881 P002.0785;08363 P002.080\
    8;08499 P002.0815;09236 P002.0801;09418 P002.0789;09868 P002.0809;10123 P002.0792;10487 P002.0\
    803;10805 P002.0793;11134 P002.0810;11359 P002.0796;11544 P002.0805;11699 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01572 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-687499) 67108864, degreeTerms% "01572 1;01574 -\
    1;05317 -1;05758 -1;06521 -1;06921 -1;08363 -1;08499 -1;09236 -1;09418 -1;09917 -1;10149 -1;10\
    543 -1;10836 -1;11134 -1;11359 -1;11544 -1;11699 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01574 P002.0776;05317 P002.0816;05758 P002.0824;06521 P002.0800;06921 P002.0787;08363 P002.080\
    8;08499 P002.0815;09236 P002.0801;09418 P002.0789;09917 P002.0812;10149 P002.0794;10543 P002.0\
    804;10836 P002.0795;11134 P002.0810;11359 P002.0796;11544 P002.0805;11699 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01572 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (82147) 33554432, degreeTerms% "01572 1;01573 -1;\
    07141 -1;07342 -1;07660 -1;07961 -1;09868 -1;10123 -1;10487 -1;10805 -1;09917 -1;10149 -1;1054\
    3 -1;10836 -1;11134 -1;11359 -1;11544 -1;11699 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01573 P002.0776;07141 P002.0811;07342 P002.0790;07660 P002.0802;07961 P002.0791;09868 P002.080\
    9;10123 P002.0792;10487 P002.0803;10805 P002.0793;09917 P002.0812;10149 P002.0794;10543 P002.0\
    804;10836 P002.0795;11134 P002.0810;11359 P002.0796;11544 P002.0805;11699 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-117749) 33554432, degreeTerms% "04161 1;04167 -\
    1;16007 -1;16081 -1;16380 -1;16651 -1;16386 -1;16657 -1;17723 -1;17904 -1;16842 -1;17213 -1;18\
    354 -1;18803 -1;18359 -1;18809 -1;19310 -1;19863 -1;16848 -1;17220 -1;18355 -1;18804 -1;18360 \
    -1;18810 -1;19311 -1;19864 -1;19933 -1;19988 -1;20333 -1;20619 -1;20339 -1;20626 -1;20735 -1;2\
    0793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04167 P002.0782;16007 P005.1771;16081 P005.1772;16380 P005.1837;16651 P005.1774;16386 P005.183\
    8;16657 P005.1776;17723 P005.1833;17904 P005.1778;16842 P005.1779;17213 P005.1780;18354 P005.1\
    781;18803 P005.1782;18359 P005.1783;18809 P005.1784;19310 P005.1785;19863 P005.1786;16848 P005\
    .1787;17220 P005.1788;18355 P005.1789;18804 P005.1790;18360 P005.1841;18810 P005.1842;19311 P0\
    05.1793;19864 P005.1794;19933 P005.1795;19988 P005.1796;20333 P005.1797;20619 P005.1798;20339 \
    P005.1799;20626 P005.1800;20735 P005.1801;20793 P005.1802"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At0
      witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2184837) 67108864, degreeTerms% "04161 1;04\
    166 -1;16053 -1;16081 -1;16589 -1;16651 -1;16595 -1;16657 -1;17875 -1;17904 -1;17143 -1;17\
    213 -1;18747 -1;18803 -1;18756 -1;18809 -1;19812 -1;19863 -1;17150 -1;17220 -1;18749 -1;18\
    804 -1;18764 -1;18810 -1;19813 -1;19864 -1;19960 -1;19988 -1;20561 -1;20619 -1;20568 -1;20\
    626 -1;20766 -1;20793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04166 P002.0782;16053 P005.1803;16081 P005.1772;16589 P005.1804;16651 P005.1774;16595 P005.180\
    5;16657 P005.1776;17875 P005.1806;17904 P005.1778;17143 P005.1807;17213 P005.1780;18747 P005.1\
    808;18803 P005.1782;18756 P005.1809;18809 P005.1784;19812 P005.1810;19863 P005.1786;17150 P005\
    .1811;17220 P005.1788;18749 P005.1812;18804 P005.1790;18764 P005.1813;18810 P005.1842;19813 P0\
    05.1814;19864 P005.1794;19960 P005.1815;19988 P005.1796;20561 P005.1816;20619 P005.1798;20568 \
    P005.1817;20626 P005.1800;20766 P005.1818;20793 P005.1802"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At1
      witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (894525) 33554432, degreeTerms% "04161 1;0416\
    5 -1;16307 -1;16380 -1;16589 -1;16651 -1;17701 -1;17723 -1;17875 -1;17904 -1;18308 -1;1835\
    4 -1;18747 -1;18803 -1;19268 -1;19310 -1;19812 -1;19863 -1;18310 -1;18355 -1;18749 -1;1880\
    4 -1;19269 -1;19311 -1;19813 -1;19864 -1;20285 -1;20333 -1;20561 -1;20619 -1;20698 -1;2073\
    5 -1;20766 -1;20793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04165 P002.0782;16307 P005.1820;16380 P005.1837;16589 P005.1804;16651 P005.1774;17701 P005.182\
    1;17723 P005.1833;17875 P005.1806;17904 P005.1778;18308 P005.1822;18354 P005.1781;18747 P005.1\
    808;18803 P005.1782;19268 P005.1823;19310 P005.1785;19812 P005.1810;19863 P005.1786;18310 P005\
    .1824;18355 P005.1789;18749 P005.1812;18804 P005.1790;19269 P005.1825;19311 P005.1793;19813 P0\
    05.1814;19864 P005.1794;20285 P005.1826;20333 P005.1797;20561 P005.1816;20619 P005.1798;20698 \
    P005.1827;20735 P005.1801;20766 P005.1818;20793 P005.1802"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At2
      witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (93365) 4194304, degreeTerms% "04161 1;04164 \
    -1;16318 -1;16386 -1;16595 -1;16657 -1;17701 -1;17723 -1;17875 -1;17904 -1;18316 -1;18359 \
    -1;18756 -1;18809 -1;19268 -1;19310 -1;19812 -1;19863 -1;18323 -1;18360 -1;18764 -1;18810 \
    -1;19269 -1;19311 -1;19813 -1;19864 -1;20291 -1;20339 -1;20568 -1;20626 -1;20698 -1;20735 \
    -1;20766 -1;20793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04164 P002.0782;16318 P005.1834;16386 P005.1838;16595 P005.1805;16657 P005.1776;17701 P005.182\
    1;17723 P005.1833;17875 P005.1806;17904 P005.1778;18316 P005.1830;18359 P005.1783;18756 P005.1\
    809;18809 P005.1784;19268 P005.1823;19310 P005.1785;19812 P005.1810;19863 P005.1786;18323 P005\
    .1835;18360 P005.1841;18764 P005.1813;18810 P005.1842;19269 P005.1825;19311 P005.1793;19813 P0\
    05.1814;19864 P005.1794;20291 P005.1832;20339 P005.1799;20568 P005.1817;20626 P005.1800;20698 \
    P005.1827;20735 P005.1801;20766 P005.1818;20793 P005.1802"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At3
      witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (557741) 33554432, degreeTerms% "04161 1;0416\
    3 -1;16798 -1;16842 -1;17143 -1;17213 -1;18308 -1;18354 -1;18747 -1;18803 -1;18316 -1;1835\
    9 -1;18756 -1;18809 -1;19268 -1;19310 -1;19812 -1;19863 -1;19911 -1;19933 -1;19960 -1;1998\
    8 -1;20285 -1;20333 -1;20561 -1;20619 -1;20291 -1;20339 -1;20568 -1;20626 -1;20698 -1;2073\
    5 -1;20766 -1;20793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04163 P002.0782;16798 P005.1829;16842 P005.1779;17143 P005.1807;17213 P005.1780;18308 P005.182\
    2;18354 P005.1781;18747 P005.1808;18803 P005.1782;18316 P005.1830;18359 P005.1783;18756 P005.1\
    809;18809 P005.1784;19268 P005.1823;19310 P005.1785;19812 P005.1810;19863 P005.1786;19911 P005\
    .1831;19933 P005.1795;19960 P005.1815;19988 P005.1796;20285 P005.1826;20333 P005.1797;20561 P0\
    05.1816;20619 P005.1798;20291 P005.1832;20339 P005.1799;20568 P005.1817;20626 P005.1800;20698 \
    P005.1827;20735 P005.1801;20766 P005.1818;20793 P005.1802"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At4
      witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-371887) 16777216, degreeTerms% "04161 1;04162 -\
    1;16804 -1;16848 -1;17150 -1;17220 -1;18310 -1;18355 -1;18749 -1;18804 -1;18323 -1;18360 -1;18\
    764 -1;18810 -1;19269 -1;19311 -1;19813 -1;19864 -1;19911 -1;19933 -1;19960 -1;19988 -1;20285 \
    -1;20333 -1;20561 -1;20619 -1;20291 -1;20339 -1;20568 -1;20626 -1;20698 -1;20735 -1;20766 -1;2\
    0793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04162 P002.0782;16804 P005.1836;16848 P005.1787;17150 P005.1811;17220 P005.1788;18310 P005.182\
    4;18355 P005.1789;18749 P005.1812;18804 P005.1790;18323 P005.1835;18360 P005.1841;18764 P005.1\
    813;18810 P005.1842;19269 P005.1825;19311 P005.1793;19813 P005.1814;19864 P005.1794;19911 P005\
    .1831;19933 P005.1795;19960 P005.1815;19988 P005.1796;20285 P005.1826;20333 P005.1797;20561 P0\
    05.1816;20619 P005.1798;20291 P005.1832;20339 P005.1799;20568 P005.1817;20626 P005.1800;20698 \
    P005.1827;20735 P005.1801;20766 P005.1818;20793 P005.1802"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At5
      witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00650 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2144589) 67108864, degreeTerms% "00650 1;0065\
    3 -1;01598 -1;01817 -1;02881 -1;03407 -1;03020 -1;03490 -1;03581 -1;03744 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00653 P001.0478;01598 P002.0768;01817 P002.0769;02881 P002.0821;03407 P002.0771;03020 P002.082\
    9;03490 P002.0773;03581 P002.0822;03744 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00650 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-177331) 16777216, degreeTerms% "00650 1;00657 \
    -1;01592 -1;01817 -1;02870 -1;03407 -1;03009 -1;03490 -1;03566 -1;03744 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00657 P001.0478;01592 P002.0776;01817 P002.0769;02870 P002.0817;03407 P002.0771;03009 P002.082\
    0;03490 P002.0773;03566 P002.0813;03744 P002.0775"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00650 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (22109) 16777216, degreeTerms% "00650 1;0065\
    2 -1;02058 -1;02881 -1;02870 -1;03407 -1;03115 -1;03581 -1;03566 -1;03744 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00652 P001.0478;02058 P002.0780;02870 P002.0817;02881 P002.0821;03407 P002.0771;03115 P002.078\
    1;03566 P002.0813;03581 P002.0822;03744 P002.0775"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00650 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-694753) 33554432, degreeTerms% "00650 1;00651 \
    -1;02269 -1;03020 -1;03009 -1;03490 -1;03115 -1;03581 -1;03566 -1;03744 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00651 P001.0478;02269 P002.0814;03009 P002.0820;03020 P002.0829;03490 P002.0773;03115 P002.078\
    1;03566 P002.0813;03581 P002.0822;03744 P002.0775"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01593 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-318425) 33554432, degreeTerms% "01593 1;01598 \
    -1;04173 -1;04417 -1;05725 -1;06888 -1;05779 -1;06934 -1;08506 -1;09431 -1;07372 -1;08007 -1;1\
    0130 -1;10817 -1;10177 -1;10871 -1;11387 -1;11724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01598 P002.0776;04173 P002.0782;04417 P002.0783;05725 P002.0823;06888 P002.0785;05779 P002.082\
    4;06934 P002.0787;08506 P002.0815;09431 P002.0789;07372 P002.0790;08007 P002.0791;10130 P002.0\
    792;10817 P002.0793;10177 P002.0825;10871 P002.0826;11387 P002.0796;11724 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01593 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-244793) 67108864, degreeTerms% "01593 1;01597 \
    -1;04296 -1;04417 -1;06486 -1;06888 -1;06542 -1;06934 -1;09250 -1;09431 -1;07695 -1;08007 -1;1\
    0508 -1;10817 -1;10606 -1;10871 -1;11569 -1;11724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01597 P002.0776;04296 P002.0818;04417 P002.0783;06486 P002.0799;06888 P002.0785;06542 P002.080\
    0;06934 P002.0787;09250 P002.0801;09431 P002.0789;07695 P002.0819;08007 P002.0791;10508 P002.0\
    803;10817 P002.0793;10606 P002.0804;10871 P002.0826;11569 P002.0805;11724 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02704


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01593 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1020681) 67108864, degreeTerms% "01593 1;01596 \
    -1;05247 -1;05725 -1;06486 -1;06888 -1;08370 -1;08506 -1;09250 -1;09431 -1;09882 -1;10130 -1;1\
    0508 -1;10817 -1;11162 -1;11387 -1;11569 -1;11724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01596 P002.0776;05247 P002.0807;05725 P002.0823;06486 P002.0799;06888 P002.0785;08370 P002.080\
    8;08506 P002.0815;09250 P002.0801;09431 P002.0789;09882 P002.0809;10130 P002.0792;10508 P002.0\
    803;10817 P002.0793;11162 P002.0810;11387 P002.0796;11569 P002.0805;11724 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01593 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-796145) 33554432, degreeTerms% "01593 1;01595 -\
    1;05338 -1;05779 -1;06542 -1;06934 -1;08370 -1;08506 -1;09250 -1;09431 -1;09966 -1;10177 -1;10\
    606 -1;10871 -1;11162 -1;11387 -1;11569 -1;11724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01595 P002.0776;05338 P002.0816;05779 P002.0824;06542 P002.0800;06934 P002.0787;08370 P002.080\
    8;08506 P002.0815;09250 P002.0801;09431 P002.0789;09966 P002.0812;10177 P002.0825;10606 P002.0\
    804;10871 P002.0826;11162 P002.0810;11387 P002.0796;11569 P002.0805;11724 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01593 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-691683) 33554432, degreeTerms% "01593 1;01594 -\
    1;07174 -1;07372 -1;07695 -1;08007 -1;09882 -1;10130 -1;10508 -1;10817 -1;09966 -1;10177 -1;10\
    606 -1;10871 -1;11162 -1;11387 -1;11569 -1;11724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01594 P002.0776;07174 P002.0811;07372 P002.0790;07695 P002.0819;08007 P002.0791;09882 P002.080\
    9;10130 P002.0792;10508 P002.0803;10817 P002.0793;09966 P002.0812;10177 P002.0825;10606 P002.0\
    804;10871 P002.0826;11162 P002.0810;11387 P002.0796;11569 P002.0805;11724 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04168 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (206995) 67108864, degreeTerms% "04168 1;0417\
    3 -1;16008 -1;16082 -1;16381 -1;16652 -1;16389 -1;16659 -1;17724 -1;17906 -1;16849 -2;1722\
    2 -2;18356 -2;18806 -2;18364 -2;18815 -2;19315 -2;19869 -2;19935 -1;19991 -1;20336 -1;2062\
    3 -1;20343 -1;20631 -1;20739 -1;20797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04173 P002.0782;16008 P005.1771;16082 P005.1772;16381 P005.1837;16652 P005.1774;16389 P005.183\
    8;16659 P005.1776;17724 P005.1833;17906 P005.1778;16849 P005.1779;17222 P005.1780;18356 P005.1\
    781;18806 P005.1782;18364 P005.1839;18815 P005.1840;19315 P005.1785;19869 P005.1786;16849 P005\
    .1787;17222 P005.1788;18356 P005.1789;18806 P005.1790;18364 P005.1841;18815 P005.1842;19315 P0\
    05.1793;19869 P005.1794;19935 P005.1843;19991 P005.1844;20336 P005.1797;20623 P005.1798;20343 \
    P005.1799;20631 P005.1800;20739 P005.1801;20797 P005.1802"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At0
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04168 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-406509) 67108864, degreeTerms% "04168 1;04172 -\
    1;16054 -1;16082 -1;16590 -1;16652 -1;16598 -1;16659 -1;17877 -1;17906 -1;17152 -2;17222 -2;18\
    751 -2;18806 -2;18767 -2;18815 -2;19818 -2;19869 -2;19968 -1;19991 -1;20565 -1;20623 -1;20573 \
    -1;20631 -1;20770 -1;20797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04172 P002.0782;16054 P005.1803;16082 P005.1772;16590 P005.1804;16652 P005.1774;16598 P005.180\
    5;16659 P005.1776;17877 P005.1806;17906 P005.1778;17152 P005.1807;17222 P005.1780;18751 P005.1\
    808;18806 P005.1782;18767 P005.1809;18815 P005.1840;19818 P005.1810;19869 P005.1786;17152 P005\
    .1811;17222 P005.1788;18751 P005.1812;18806 P005.1790;18767 P005.1813;18815 P005.1842;19818 P0\
    05.1814;19869 P005.1794;19968 P005.1815;19991 P005.1844;20565 P005.1816;20623 P005.1798;20573 \
    P005.1817;20631 P005.1800;20770 P005.1818;20797 P005.1802"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At1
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04168 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (12721) 4194304, degreeTerms% "04168 1;04171 \
    -1;16308 -1;16381 -1;16590 -1;16652 -1;17702 -1;17724 -1;17877 -1;17906 -1;18311 -2;18356 \
    -2;18751 -2;18806 -2;19273 -2;19315 -2;19818 -2;19869 -2;20288 -1;20336 -1;20565 -1;20623 \
    -1;20702 -1;20739 -1;20770 -1;20797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04171 P002.0782;16308 P005.1820;16381 P005.1837;16590 P005.1804;16652 P005.1774;17702 P005.182\
    1;17724 P005.1833;17877 P005.1806;17906 P005.1778;18311 P005.1822;18356 P005.1781;18751 P005.1\
    808;18806 P005.1782;19273 P005.1823;19315 P005.1785;19818 P005.1810;19869 P005.1786;18311 P005\
    .1824;18356 P005.1789;18751 P005.1812;18806 P005.1790;19273 P005.1825;19315 P005.1793;19818 P0\
    05.1814;19869 P005.1794;20288 P005.1826;20336 P005.1797;20565 P005.1816;20623 P005.1798;20702 \
    P005.1827;20739 P005.1801;20770 P005.1818;20797 P005.1802"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At2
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04168 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (396223) 33554432, degreeTerms% "04168 1;0417\
    0 -1;16321 -1;16389 -1;16598 -1;16659 -1;17702 -1;17724 -1;17877 -1;17906 -1;18325 -2;1836\
    4 -2;18767 -2;18815 -2;19273 -2;19315 -2;19818 -2;19869 -2;20295 -1;20343 -1;20573 -1;2063\
    1 -1;20702 -1;20739 -1;20770 -1;20797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04170 P002.0782;16321 P005.1834;16389 P005.1838;16598 P005.1805;16659 P005.1776;17702 P005.182\
    1;17724 P005.1833;17877 P005.1806;17906 P005.1778;18325 P005.1830;18364 P005.1839;18767 P005.1\
    809;18815 P005.1840;19273 P005.1823;19315 P005.1785;19818 P005.1810;19869 P005.1786;18325 P005\
    .1835;18364 P005.1841;18767 P005.1813;18815 P005.1842;19273 P005.1825;19315 P005.1793;19818 P0\
    05.1814;19869 P005.1794;20295 P005.1832;20343 P005.1799;20573 P005.1817;20631 P005.1800;20702 \
    P005.1827;20739 P005.1801;20770 P005.1818;20797 P005.1802"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At3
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04168 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (124537) 8388608, degreeTerms% "04168 1;0416\
    9 -1;16805 -1;16849 -1;17152 -1;17222 -1;18311 -1;18356 -1;18751 -1;18806 -1;18325 -1;1836\
    4 -1;18767 -1;18815 -1;19273 -1;19315 -1;19818 -1;19869 -1;19917 -1;19935 -1;19968 -1;1999\
    1 -1;20288 -1;20336 -1;20565 -1;20623 -1;20295 -1;20343 -1;20573 -1;20631 -1;20702 -1;2073\
    9 -1;20770 -1;20797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04169 P005.1828;16805 P005.1829;16849 P005.1779;17152 P005.1807;17222 P005.1780;18311 P005.182\
    2;18356 P005.1781;18751 P005.1808;18806 P005.1782;18325 P005.1830;18364 P005.1839;18767 P005.1\
    809;18815 P005.1840;19273 P005.1823;19315 P005.1785;19818 P005.1810;19869 P005.1786;19917 P005\
    .1831;19935 P005.1843;19968 P005.1815;19991 P005.1844;20288 P005.1826;20336 P005.1797;20565 P0\
    05.1816;20623 P005.1798;20295 P005.1832;20343 P005.1799;20573 P005.1817;20631 P005.1800;20702 \
    P005.1827;20739 P005.1801;20770 P005.1818;20797 P005.1802"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At4
      witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (124537) 8388608, degreeTerms% "04168 1;0416\
    9 -1;16805 -1;16849 -1;17152 -1;17222 -1;18311 -1;18356 -1;18751 -1;18806 -1;18325 -1;1836\
    4 -1;18767 -1;18815 -1;19273 -1;19315 -1;19818 -1;19869 -1;19917 -1;19935 -1;19968 -1;1999\
    1 -1;20288 -1;20336 -1;20565 -1;20623 -1;20295 -1;20343 -1;20573 -1;20631 -1;20702 -1;2073\
    9 -1;20770 -1;20797 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00670 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (3751265) 67108864, degreeTerms% "00670 1;00673 -\
    1;01619 -1;01830 -1;02923 -1;03442 -1;02978 -1;03436 -1;03602 -1;03757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00673 P001.0478;01619 P002.0830;01830 P002.0769;02978 P002.0821;03436 P002.0771;02923 P002.082\
    9;03442 P002.0831;03602 P002.0832;03757 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00670 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1704235) 33554432, degreeTerms% "00670 1;00676 \
    -1;01613 -1;01830 -1;02967 -1;03442 -1;02912 -1;03436 -1;03587 -1;03757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00676 P001.0478;01613 P002.0776;01830 P002.0769;02912 P002.0817;03436 P002.0771;02967 P002.082\
    0;03442 P002.0831;03587 P002.0813;03757 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00670 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (2747801) 67108864, degreeTerms% "00670 1;00671 \
    -1;02142 -1;02923 -1;02967 -1;03442 -1;03168 -1;03602 -1;03587 -1;03757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00671 P001.0478;02142 P002.0833;02967 P002.0820;02923 P002.0829;03442 P002.0831;03168 P002.078\
    1;03587 P002.0813;03602 P002.0832;03757 P002.0775"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00670 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (716309) 33554432, degreeTerms% "00670 1;00672 -\
    1;02137 -1;02978 -1;02912 -1;03436 -1;03168 -1;03602 -1;03587 -1;03757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00672 P001.0478;02137 P002.0780;02912 P002.0817;02978 P002.0821;03436 P002.0771;03168 P002.078\
    1;03587 P002.0813;03602 P002.0832;03757 P002.0775"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01614 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-274385) 8388608, degreeTerms% "01614 1;01619 -\
    1;04179 -1;04424 -1;05739 -1;06902 -1;05765 -1;06928 -1;08513 -1;09438 -1;07378 -1;08014 -1;10\
    137 -1;10824 -1;10170 -1;10864 -1;11394 -1;11731 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01619 P002.0776;04179 P002.0782;04424 P002.0783;05739 P002.0823;06902 P002.0785;05765 P002.082\
    4;06928 P002.0787;08513 P002.0815;09438 P002.0789;07378 P002.0790;08014 P002.0791;10137 P002.0\
    792;10824 P002.0793;10170 P002.0825;10864 P002.0826;11394 P002.0796;11731 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01614 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-503631) 67108864, degreeTerms% "01614 1;01618 \
    -1;04300 -1;04424 -1;06500 -1;06902 -1;06528 -1;06928 -1;09257 -1;09438 -1;07699 -1;08014 -1;1\
    0515 -1;10824 -1;10599 -1;10864 -1;11576 -1;11731 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01618 P002.0776;04300 P005.1849;04424 P002.0783;06500 P002.0799;06902 P002.0785;06528 P002.080\
    0;06928 P002.0787;09257 P002.0801;09438 P002.0789;07699 P005.1850;08014 P002.0791;10515 P002.0\
    803;10824 P002.0793;10599 P002.0804;10864 P002.0826;11576 P002.0805;11731 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01614 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-366061) 8388608, degreeTerms% "01614 1;01617 -\
    1;05261 -1;05739 -1;06500 -1;06902 -1;08384 -1;08513 -1;09257 -1;09438 -1;09889 -1;10137 -1;10\
    515 -1;10824 -1;11169 -1;11394 -1;11576 -1;11731 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01617 P002.0776;05261 P002.0807;05739 P002.0823;06500 P002.0799;06902 P002.0785;08384 P002.080\
    8;08513 P002.0815;09257 P002.0801;09438 P002.0789;09889 P002.0809;10137 P002.0792;10515 P002.0\
    803;10824 P002.0793;11169 P002.0810;11394 P002.0796;11576 P002.0805;11731 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02720


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01614 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-179471) 16777216, degreeTerms% "01614 1;01616 -\
    1;05324 -1;05765 -1;06528 -1;06928 -1;08384 -1;08513 -1;09257 -1;09438 -1;09959 -1;10170 -1;10\
    599 -1;10864 -1;11169 -1;11394 -1;11576 -1;11731 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01616 P002.0776;05324 P002.0816;05765 P002.0824;06528 P002.0800;06928 P002.0787;08384 P002.080\
    8;08513 P002.0815;09257 P002.0801;09438 P002.0789;09959 P002.0812;10170 P002.0825;10599 P002.0\
    804;10864 P002.0826;11169 P002.0810;11394 P002.0796;11576 P002.0805;11731 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01614 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-600217) 16777216, degreeTerms% "01614 1;01615 -\
    1;07181 -1;07378 -1;07699 -1;08014 -1;09889 -1;10137 -1;10515 -1;10824 -1;09959 -1;10170 -1;10\
    599 -1;10864 -1;11169 -1;11394 -1;11576 -1;11731 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01615 P002.0776;07181 P002.0811;07378 P002.0790;07699 P005.1850;08014 P002.0791;09889 P002.080\
    9;10137 P002.0792;10515 P002.0803;10824 P002.0793;09959 P002.0812;10170 P002.0825;10599 P002.0\
    804;10864 P002.0826;11169 P002.0810;11394 P002.0796;11576 P002.0805;11731 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04174 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-510427) 67108864, degreeTerms% "04174 1;04179 -\
    1;16009 -1;16083 -1;16383 -1;16654 -1;16387 -1;16658 -1;17725 -1;17907 -1;16850 -2;17223 -2;18\
    357 -2;18807 -2;18363 -2;18814 -2;19316 -2;19870 -2;19936 -1;19992 -1;20337 -1;20624 -1;20342 \
    -1;20630 -1;20740 -1;20798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04179 P002.0782;16009 P005.1771;16083 P005.1772;16383 P005.1837;16654 P005.1774;16387 P005.183\
    8;16658 P005.1776;17725 P005.1833;17907 P005.1778;16850 P005.1779;17223 P005.1780;18357 P005.1\
    781;18807 P005.1782;18363 P005.1839;18814 P005.1840;19316 P005.1785;19870 P005.1786;16850 P005\
    .1787;17223 P005.1788;18357 P005.1789;18807 P005.1790;18363 P005.1841;18814 P005.1842;19316 P0\
    05.1793;19870 P005.1794;19936 P005.1843;19992 P005.1844;20337 P005.1797;20624 P005.1798;20342 \
    P005.1799;20630 P005.1800;20740 P005.1801;20798 P005.1802"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At0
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04174 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-102069) 8388608, degreeTerms% "04174 1;0417\
    8 -1;16055 -1;16083 -1;16592 -1;16654 -1;16596 -1;16658 -1;17878 -1;17907 -1;17153 -2;1722\
    3 -2;18752 -2;18807 -2;18766 -2;18814 -2;19819 -2;19870 -2;19969 -1;19992 -1;20566 -1;2062\
    4 -1;20572 -1;20630 -1;20771 -1;20798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04178 P002.0782;16055 P005.1803;16083 P005.1772;16592 P005.1804;16654 P005.1774;16596 P005.180\
    5;16658 P005.1776;17878 P005.1806;17907 P005.1778;17153 P005.1807;17223 P005.1780;18752 P005.1\
    808;18807 P005.1782;18766 P005.1809;18814 P005.1840;19819 P005.1810;19870 P005.1786;17153 P005\
    .1811;17223 P005.1788;18752 P005.1812;18807 P005.1790;18766 P005.1813;18814 P005.1842;19819 P0\
    05.1814;19870 P005.1794;19969 P005.1815;19992 P005.1844;20566 P005.1816;20624 P005.1798;20572 \
    P005.1817;20630 P005.1800;20771 P005.1818;20798 P005.1802"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At1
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04174 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (95819) 16777216, degreeTerms% "04174 1;0417\
    7 -1;16310 -1;16383 -1;16592 -1;16654 -1;17704 -1;17725 -1;17878 -1;17907 -1;18312 -2;1835\
    7 -2;18752 -2;18807 -2;19274 -2;19316 -2;19819 -2;19870 -2;20289 -1;20337 -1;20566 -1;2062\
    4 -1;20703 -1;20740 -1;20771 -1;20798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04177 P002.0782;16310 P005.1820;16383 P005.1837;16592 P005.1804;16654 P005.1774;17704 P005.182\
    1;17725 P005.1833;17878 P005.1806;17907 P005.1778;18312 P005.1822;18357 P005.1781;18752 P005.1\
    808;18807 P005.1782;19274 P005.1823;19316 P005.1785;19819 P005.1810;19870 P005.1786;18312 P005\
    .1824;18357 P005.1789;18752 P005.1812;18807 P005.1790;19274 P005.1825;19316 P005.1793;19819 P0\
    05.1814;19870 P005.1794;20289 P005.1826;20337 P005.1797;20566 P005.1816;20624 P005.1798;20703 \
    P005.1827;20740 P005.1801;20771 P005.1818;20798 P005.1802"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At2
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04174 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (21249) 4194304, degreeTerms% "04174 1;04176 \
    -1;16319 -1;16387 -1;16596 -1;16658 -1;17704 -1;17725 -1;17878 -1;17907 -1;18324 -2;18363 \
    -2;18766 -2;18814 -2;19274 -2;19316 -2;19819 -2;19870 -2;20294 -1;20342 -1;20572 -1;20630 \
    -1;20703 -1;20740 -1;20771 -1;20798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04176 P002.0782;16319 P005.1834;16387 P005.1838;16596 P005.1805;16658 P005.1776;17704 P005.182\
    1;17725 P005.1833;17878 P005.1806;17907 P005.1778;18324 P005.1830;18363 P005.1839;18766 P005.1\
    809;18814 P005.1840;19274 P005.1823;19316 P005.1785;19819 P005.1810;19870 P005.1786;18324 P005\
    .1835;18363 P005.1841;18766 P005.1813;18814 P005.1842;19274 P005.1825;19316 P005.1793;19819 P0\
    05.1814;19870 P005.1794;20294 P005.1832;20342 P005.1799;20572 P005.1817;20630 P005.1800;20703 \
    P005.1827;20740 P005.1801;20771 P005.1818;20798 P005.1802"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At3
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04174 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (212251) 33554432, degreeTerms% "04174 1;0417\
    5 -1;16806 -1;16850 -1;17153 -1;17223 -1;18312 -1;18357 -1;18752 -1;18807 -1;18324 -1;1836\
    3 -1;18766 -1;18814 -1;19274 -1;19316 -1;19819 -1;19870 -1;19918 -1;19936 -1;19969 -1;1999\
    2 -1;20289 -1;20337 -1;20566 -1;20624 -1;20294 -1;20342 -1;20572 -1;20630 -1;20703 -1;2074\
    0 -1;20771 -1;20798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04175 P005.1828;16806 P005.1829;16850 P005.1779;17153 P005.1807;17223 P005.1780;18312 P005.182\
    2;18357 P005.1781;18752 P005.1808;18807 P005.1782;18324 P005.1830;18363 P005.1839;18766 P005.1\
    809;18814 P005.1840;19274 P005.1823;19316 P005.1785;19819 P005.1810;19870 P005.1786;19918 P005\
    .1831;19936 P005.1843;19969 P005.1815;19992 P005.1844;20289 P005.1826;20337 P005.1797;20566 P0\
    05.1816;20624 P005.1798;20294 P005.1832;20342 P005.1799;20572 P005.1817;20630 P005.1800;20703 \
    P005.1827;20740 P005.1801;20771 P005.1818;20798 P005.1802"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At4
      witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (212251) 33554432, degreeTerms% "04174 1;0417\
    5 -1;16806 -1;16850 -1;17153 -1;17223 -1;18312 -1;18357 -1;18752 -1;18807 -1;18324 -1;1836\
    3 -1;18766 -1;18814 -1;19274 -1;19316 -1;19819 -1;19870 -1;19918 -1;19936 -1;19969 -1;1999\
    2 -1;20289 -1;20337 -1;20566 -1;20624 -1;20294 -1;20342 -1;20572 -1;20630 -1;20703 -1;2074\
    0 -1;20771 -1;20798 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01631 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1740535) 67108864, degreeTerms% "01631 1;01635 \
    -1;04185 -1;04429 -1;05784 -2;06946 -2;08517 -1;09443 -1;07330 -1;07954 -1;10144 -2;10831 -2;1\
    1400 -1;11737 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01635 P002.0776;04185 P002.0782;04429 P002.0783;05784 P002.0784;06946 P002.0785;05784 P002.078\
    6;06946 P002.0787;08517 P002.0815;09443 P002.0789;07330 P002.0790;07954 P002.0791;10144 P002.0\
    792;10831 P002.0793;10144 P002.0794;10831 P002.0795;11400 P002.0796;11737 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01631 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-238563) 8388608, degreeTerms% "01631 1;0163\
    4 -1;04313 -1;04429 -1;06556 -2;06946 -2;09277 -1;09443 -1;07653 -1;07954 -1;10536 -2;1083\
    1 -2;11582 -1;11737 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01634 P002.0776;04313 P002.0798;04429 P002.0783;06556 P002.0799;06946 P002.0785;06556 P002.080\
    0;06946 P002.0787;09277 P002.0801;09443 P002.0789;07653 P002.0802;07954 P002.0791;10536 P002.0\
    803;10831 P002.0793;10536 P002.0804;10831 P002.0795;11582 P002.0805;11737 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01631 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2474961) 67108864, degreeTerms% "01631 1;0\
    1633 -1;05345 -1;05784 -1;06556 -1;06946 -1;08423 -1;08517 -1;09277 -1;09443 -1;09910 -1;1\
    0144 -1;10536 -1;10831 -1;11175 -1;11400 -1;11582 -1;11737 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01633 P002.0806;05345 P002.0807;05784 P002.0784;06556 P002.0799;06946 P002.0785;08423 P002.080\
    8;08517 P002.0815;09277 P002.0801;09443 P002.0789;09910 P002.0809;10144 P002.0792;10536 P002.0\
    803;10831 P002.0793;11175 P002.0810;11400 P002.0796;11582 P002.0805;11737 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2474961) 67108864, degreeTerms% "01631 1;0\
    1633 -1;05345 -1;05784 -1;06556 -1;06946 -1;08423 -1;08517 -1;09277 -1;09443 -1;09910 -1;1\
    0144 -1;10536 -1;10831 -1;11175 -1;11400 -1;11582 -1;11737 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01631 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-278217) 33554432, degreeTerms% "01631 1;01632 \
    -1;07134 -1;07330 -1;07653 -1;07954 -1;09910 -2;10144 -2;10536 -2;10831 -2;11175 -1;11400 -1;1\
    1582 -1;11737 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01632 P002.0776;07134 P002.0811;07330 P002.0790;07653 P002.0802;07954 P002.0791;09910 P002.080\
    9;10144 P002.0792;10536 P002.0803;10831 P002.0793;09910 P002.0812;10144 P002.0794;10536 P002.0\
    804;10831 P002.0795;11175 P002.0810;11400 P002.0796;11582 P002.0805;11737 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-919465) 67108864, degreeTerms% "04180 1;04185 \
    -1;16010 -1;16084 -1;16390 -2;16661 -2;17726 -1;17908 -1;16840 -1;17212 -1;18358 -2;18808 -2;1\
    9317 -1;19871 -1;16852 -1;17225 -1;18365 -2;18816 -2;19322 -1;19877 -1;19931 -1;19986 -1;2034\
    4 -2;20632 -2;20741 -1;20799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04185 P002.0782;16010 P005.1771;16084 P005.1772;16390 P005.1773;16661 P005.1774;16390 P005.177\
    5;16661 P005.1776;17726 P005.1833;17908 P005.1778;16840 P005.1779;17212 P005.1780;18358 P005.1\
    781;18808 P005.1782;18358 P005.1783;18808 P005.1784;19317 P005.1785;19871 P005.1786;16852 P005\
    .1787;17225 P005.1788;18365 P005.1789;18816 P005.1790;18365 P005.1791;18816 P005.1792;19322 P0\
    05.1793;19877 P005.1794;19931 P005.1795;19986 P005.1796;20344 P005.1797;20632 P005.1798;20344 \
    P005.1799;20632 P005.1800;20741 P005.1801;20799 P005.1802"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1300685) 67108864, degreeTerms% "04180 1;04184 \
    -1;16057 -1;16084 -1;16600 -2;16661 -2;17881 -1;17908 -1;17142 -1;17212 -1;18755 -2;18808 -2;1\
    9820 -1;19871 -1;17155 -1;17225 -1;18770 -2;18816 -2;19826 -1;19877 -1;19958 -1;19986 -1;2057\
    4 -2;20632 -2;20772 -1;20799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04184 P002.0782;16057 P005.1803;16084 P005.1772;16600 P005.1804;16661 P005.1774;16600 P005.180\
    5;16661 P005.1776;17881 P005.1806;17908 P005.1778;17142 P005.1807;17212 P005.1780;18755 P005.1\
    808;18808 P005.1782;18755 P005.1809;18808 P005.1784;19820 P005.1810;19871 P005.1786;17155 P005\
    .1811;17225 P005.1788;18770 P005.1812;18816 P005.1790;18770 P005.1813;18816 P005.1792;19826 P0\
    05.1814;19877 P005.1794;19958 P005.1815;19986 P005.1796;20574 P005.1816;20632 P005.1798;20574 \
    P005.1817;20632 P005.1800;20772 P005.1818;20799 P005.1802"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-188327) 33554432, degreeTerms% "04180 1;04\
    183 -1;16322 -1;16390 -1;16600 -1;16661 -1;17710 -1;17726 -1;17881 -1;17908 -1;18315 -1;18\
    358 -1;18755 -1;18808 -1;19275 -1;19317 -1;19820 -1;19871 -1;18328 -1;18365 -1;18770 -1;18\
    816 -1;19280 -1;19322 -1;19826 -1;19877 -1;20296 -1;20344 -1;20574 -1;20632 -1;20704 -1;20\
    741 -1;20772 -1;20799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04183 P005.1819;16322 P005.1820;16390 P005.1773;16600 P005.1804;16661 P005.1774;17710 P005.182\
    1;17726 P005.1833;17881 P005.1806;17908 P005.1778;18315 P005.1822;18358 P005.1781;18755 P005.1\
    808;18808 P005.1782;19275 P005.1823;19317 P005.1785;19820 P005.1810;19871 P005.1786;18328 P005\
    .1824;18365 P005.1789;18770 P005.1812;18816 P005.1790;19280 P005.1825;19322 P005.1793;19826 P0\
    05.1814;19877 P005.1794;20296 P005.1826;20344 P005.1797;20574 P005.1816;20632 P005.1798;20704 \
    P005.1827;20741 P005.1801;20772 P005.1818;20799 P005.1802"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02736


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-188327) 33554432, degreeTerms% "04180 1;04183 -\
    1;16322 -1;16390 -1;16600 -1;16661 -1;17710 -1;17726 -1;17881 -1;17908 -1;18315 -1;18358 -1;18\
    755 -1;18808 -1;19275 -1;19317 -1;19820 -1;19871 -1;18328 -1;18365 -1;18770 -1;18816 -1;19280 \
    -1;19322 -1;19826 -1;19877 -1;20296 -1;20344 -1;20574 -1;20632 -1;20704 -1;20741 -1;20772 -1;2\
    0799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04183 P005.1819;16322 P005.1820;16390 P005.1773;16600 P005.1804;16661 P005.1774;17710 P005.182\
    1;17726 P005.1833;17881 P005.1806;17908 P005.1778;18315 P005.1822;18358 P005.1781;18755 P005.1\
    808;18808 P005.1782;19275 P005.1823;19317 P005.1785;19820 P005.1810;19871 P005.1786;18328 P005\
    .1824;18365 P005.1789;18770 P005.1812;18816 P005.1790;19280 P005.1825;19322 P005.1793;19826 P0\
    05.1814;19877 P005.1794;20296 P005.1826;20344 P005.1797;20574 P005.1816;20632 P005.1798;20704 \
    P005.1827;20741 P005.1801;20772 P005.1818;20799 P005.1802"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At2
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1975) 524288, degreeTerms% "04180 1;04182 -1;16\
    797 -1;16840 -1;17142 -1;17212 -1;18315 -2;18358 -2;18755 -2;18808 -2;19275 -1;19317 -1;19820 \
    -1;19871 -1;19909 -1;19931 -1;19958 -1;19986 -1;20296 -2;20344 -2;20574 -2;20632 -2;20704 -1;2\
    0741 -1;20772 -1;20799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04182 P002.0782;16797 P005.1829;16840 P005.1779;17142 P005.1807;17212 P005.1780;18315 P005.182\
    2;18358 P005.1781;18755 P005.1808;18808 P005.1782;18315 P005.1830;18358 P005.1783;18755 P005.1\
    809;18808 P005.1784;19275 P005.1823;19317 P005.1785;19820 P005.1810;19871 P005.1786;19909 P005\
    .1831;19931 P005.1795;19958 P005.1815;19986 P005.1796;20296 P005.1826;20344 P005.1797;20574 P0\
    05.1816;20632 P005.1798;20296 P005.1832;20344 P005.1799;20574 P005.1817;20632 P005.1800;20704 \
    P005.1827;20741 P005.1801;20772 P005.1818;20799 P005.1802"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At4
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1660477) 67108864, degreeTerms% "04180 1;04181 \
    -1;16808 -1;16852 -1;17155 -1;17225 -1;18328 -2;18365 -2;18770 -2;18816 -2;19280 -1;19322 -1;1\
    9826 -1;19877 -1;19909 -1;19931 -1;19958 -1;19986 -1;20296 -2;20344 -2;20574 -2;20632 -2;2070\
    4 -1;20741 -1;20772 -1;20799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04181 P002.0782;16808 P005.1836;16852 P005.1787;17155 P005.1811;17225 P005.1788;18328 P005.182\
    4;18365 P005.1789;18770 P005.1812;18816 P005.1790;18328 P005.1835;18365 P005.1791;18770 P005.1\
    813;18816 P005.1792;19280 P005.1825;19322 P005.1793;19826 P005.1814;19877 P005.1794;19909 P005\
    .1831;19931 P005.1795;19958 P005.1815;19986 P005.1796;20296 P005.1826;20344 P005.1797;20574 P0\
    05.1816;20632 P005.1798;20296 P005.1832;20344 P005.1799;20574 P005.1817;20632 P005.1800;20704 \
    P005.1827;20741 P005.1801;20772 P005.1818;20799 P005.1802"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At5
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04186 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (903977) 67108864, degreeTerms% "04186 1;0419\
    0 -1;16011 -1;16085 -1;16391 -2;16662 -2;17727 -1;17909 -1;16843 -2;17214 -2;18360 -4;1881\
    0 -4;19318 -2;19872 -2;19932 -1;19987 -1;20345 -2;20633 -2;20742 -1;20800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04190 P002.0782;16011 P005.1771;16085 P005.1772;16391 P005.1773;16662 P005.1774;16391 P005.177\
    5;16662 P005.1776;17727 P005.1833;17909 P005.1778;16843 P005.1779;17214 P005.1780;18360 P005.1\
    781;18810 P005.1782;18360 P005.1783;18810 P005.1784;19318 P005.1785;19872 P005.1786;16843 P005\
    .1787;17214 P005.1788;18360 P005.1789;18810 P005.1790;18360 P005.1791;18810 P005.1792;19318 P0\
    05.1793;19872 P005.1794;19932 P005.1795;19987 P005.1796;20345 P005.1797;20633 P005.1798;20345 \
    P005.1799;20633 P005.1800;20742 P005.1801;20800 P005.1802"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At0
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04186 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1039895) 33554432, degreeTerms% "04186 1;04189 \
    -1;16058 -1;16085 -1;16601 -2;16662 -2;17882 -1;17909 -1;17144 -2;17214 -2;18757 -4;18810 -4;1\
    9821 -2;19872 -2;19959 -1;19987 -1;20575 -2;20633 -2;20773 -1;20800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04189 P002.0782;16058 P005.1803;16085 P005.1772;16601 P005.1804;16662 P005.1774;16601 P005.180\
    5;16662 P005.1776;17882 P005.1806;17909 P005.1778;17144 P005.1807;17214 P005.1780;18757 P005.1\
    808;18810 P005.1782;18757 P005.1809;18810 P005.1784;19821 P005.1810;19872 P005.1786;17144 P005\
    .1811;17214 P005.1788;18757 P005.1812;18810 P005.1790;18757 P005.1813;18810 P005.1792;19821 P0\
    05.1814;19872 P005.1794;19959 P005.1815;19987 P005.1796;20575 P005.1816;20633 P005.1798;20575 \
    P005.1817;20633 P005.1800;20773 P005.1818;20800 P005.1802"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At1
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04186 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-36263) 4194304, degreeTerms% "04186 1;0418\
    8 -1;16323 -1;16391 -1;16601 -1;16662 -1;17711 -1;17727 -1;17882 -1;17909 -1;18317 -2;1836\
    0 -2;18757 -2;18810 -2;19276 -2;19318 -2;19821 -2;19872 -2;20297 -1;20345 -1;20575 -1;2063\
    3 -1;20705 -1;20742 -1;20773 -1;20800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04188 P005.1819;16323 P005.1820;16391 P005.1773;16601 P005.1804;16662 P005.1774;17711 P005.182\
    1;17727 P005.1833;17882 P005.1806;17909 P005.1778;18317 P005.1822;18360 P005.1781;18757 P005.1\
    808;18810 P005.1782;19276 P005.1823;19318 P005.1785;19821 P005.1810;19872 P005.1786;18317 P005\
    .1824;18360 P005.1789;18757 P005.1812;18810 P005.1790;19276 P005.1825;19318 P005.1793;19821 P0\
    05.1814;19872 P005.1794;20297 P005.1826;20345 P005.1797;20575 P005.1816;20633 P005.1798;20705 \
    P005.1827;20742 P005.1801;20773 P005.1818;20800 P005.1802"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At2
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-36263) 4194304, degreeTerms% "04186 1;0418\
    8 -1;16323 -1;16391 -1;16601 -1;16662 -1;17711 -1;17727 -1;17882 -1;17909 -1;18317 -2;1836\
    0 -2;18757 -2;18810 -2;19276 -2;19318 -2;19821 -2;19872 -2;20297 -1;20345 -1;20575 -1;2063\
    3 -1;20705 -1;20742 -1;20773 -1;20800 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04186 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-597047) 67108864, degreeTerms% "04186 1;04187 -\
    1;16799 -1;16843 -1;17144 -1;17214 -1;18317 -2;18360 -2;18757 -2;18810 -2;19276 -1;19318 -1;19\
    821 -1;19872 -1;19910 -1;19932 -1;19959 -1;19987 -1;20297 -2;20345 -2;20575 -2;20633 -2;20705 \
    -1;20742 -1;20773 -1;20800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04187 P005.1828;16799 P005.1829;16843 P005.1779;17144 P005.1807;17214 P005.1780;18317 P005.182\
    2;18360 P005.1781;18757 P005.1808;18810 P005.1782;18317 P005.1830;18360 P005.1783;18757 P005.1\
    809;18810 P005.1784;19276 P005.1823;19318 P005.1785;19821 P005.1810;19872 P005.1786;19910 P005\
    .1831;19932 P005.1795;19959 P005.1815;19987 P005.1796;20297 P005.1826;20345 P005.1797;20575 P0\
    05.1816;20633 P005.1798;20297 P005.1832;20345 P005.1799;20575 P005.1817;20633 P005.1800;20705 \
    P005.1827;20742 P005.1801;20773 P005.1818;20800 P005.1802"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At4
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-597047) 67108864, degreeTerms% "04186 1;04187 -\
    1;16799 -1;16843 -1;17144 -1;17214 -1;18317 -2;18360 -2;18757 -2;18810 -2;19276 -1;19318 -1;19\
    821 -1;19872 -1;19910 -1;19932 -1;19959 -1;19987 -1;20297 -2;20345 -2;20575 -2;20633 -2;20705 \
    -1;20742 -1;20773 -1;20800 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01651 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3430155) 67108864, degreeTerms% "01651 1;01656 \
    -1;04197 -1;04435 -1;05789 -1;06953 -1;05796 -1;06959 -1;08522 -1;09455 -1;07349 -1;07974 -1;1\
    0156 -1;10850 -1;10163 -1;10857 -1;11420 -1;11749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01656 P002.0776;04197 P002.0782;04435 P002.0783;05789 P002.0784;06953 P002.0785;05796 P002.078\
    6;06959 P002.0787;08522 P002.0815;09455 P002.0789;07349 P002.0790;07974 P002.0791;10156 P002.0\
    792;10850 P002.0793;10163 P002.0794;10857 P002.0795;11420 P002.0796;11749 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01651 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-28115) 1048576, degreeTerms% "01651 1;0165\
    5 -1;04306 -1;04435 -1;06563 -1;06953 -1;06577 -1;06959 -1;09290 -1;09455 -1;07671 -1;0797\
    4 -1;10557 -1;10850 -1;10564 -1;10857 -1;11594 -1;11749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01655 P002.0776;04306 P002.0818;04435 P002.0783;06563 P002.0799;06953 P002.0785;06577 P002.080\
    0;06959 P002.0787;09290 P002.0801;09455 P002.0789;07671 P002.0802;07974 P002.0791;10557 P002.0\
    803;10850 P002.0793;10564 P002.0804;10857 P002.0795;11594 P002.0805;11749 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01651 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-115611) 4194304, degreeTerms% "01651 1;01654 -\
    1;05352 -1;05789 -1;06563 -1;06953 -1;08430 -1;08522 -1;09290 -1;09455 -1;09924 -1;10156 -1;10\
    557 -1;10850 -1;11195 -1;11420 -1;11594 -1;11749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01654 P002.0776;05352 P002.0807;05789 P002.0784;06563 P002.0799;06953 P002.0785;08430 P002.080\
    8;08522 P002.0815;09290 P002.0801;09455 P002.0789;09924 P002.0809;10156 P002.0792;10557 P002.0\
    803;10850 P002.0793;11195 P002.0810;11420 P002.0796;11594 P002.0805;11749 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01651 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1516083) 33554432, degreeTerms% "01651 1;0\
    1653 -1;05366 -1;05796 -1;06577 -1;06959 -1;08430 -1;08522 -1;09290 -1;09455 -1;09931 -1;1\
    0163 -1;10564 -1;10857 -1;11195 -1;11420 -1;11594 -1;11749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01653 P002.0776;05366 P002.0816;05796 P002.0786;06577 P002.0800;06959 P002.0787;08430 P002.080\
    8;08522 P002.0815;09290 P002.0801;09455 P002.0789;09931 P002.0812;10163 P002.0794;10564 P002.0\
    804;10857 P002.0795;11195 P002.0810;11420 P002.0796;11594 P002.0805;11749 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01651 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5870033) 67108864, degreeTerms% "01651 1;0\
    1652 -1;07148 -1;07349 -1;07671 -1;07974 -1;09924 -1;10156 -1;10557 -1;10850 -1;09931 -1;1\
    0163 -1;10564 -1;10857 -1;11195 -1;11420 -1;11594 -1;11749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01652 P002.0776;07148 P002.0811;07349 P002.0790;07671 P002.0802;07974 P002.0791;09924 P002.080\
    9;10156 P002.0792;10557 P002.0803;10850 P002.0793;09931 P002.0812;10163 P002.0794;10564 P002.0\
    804;10857 P002.0795;11195 P002.0810;11420 P002.0796;11594 P002.0805;11749 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-23059) 67108864, degreeTerms% "04191 1;04197 -\
    1;16012 -1;16086 -1;16392 -1;16663 -1;16393 -1;16664 -1;17728 -1;17911 -1;16844 -1;17216 -1;18\
    361 -1;18812 -1;18362 -1;18813 -1;19321 -1;19876 -1;16853 -1;17227 -1;18366 -1;18818 -1;18367 \
    -1;18819 -1;19325 -1;19881 -1;19934 -1;19990 -1;20349 -1;20638 -1;20350 -1;20639 -1;20746 -1;2\
    0803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04197 P002.0782;16012 P005.1771;16086 P005.1772;16392 P005.1773;16663 P005.1774;16393 P005.177\
    5;16664 P005.1776;17728 P005.1833;17911 P005.1778;16844 P005.1779;17216 P005.1780;18361 P005.1\
    781;18812 P005.1782;18362 P005.1783;18813 P005.1784;19321 P005.1785;19876 P005.1786;16853 P005\
    .1787;17227 P005.1788;18366 P005.1789;18818 P005.1790;18367 P005.1791;18819 P005.1792;19325 P0\
    05.1793;19881 P005.1794;19934 P005.1795;19990 P005.1796;20349 P005.1797;20638 P005.1798;20350 \
    P005.1799;20639 P005.1800;20746 P005.1801;20803 P005.1802"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2198183) 67108864, degreeTerms% "04191 1;0\
    4196 -1;16059 -1;16086 -1;16602 -1;16663 -1;16604 -1;16664 -1;17884 -1;17911 -1;17146 -1;1\
    7216 -1;18759 -1;18812 -1;18760 -1;18813 -1;19825 -1;19876 -1;17157 -1;17227 -1;18772 -1;1\
    8818 -1;18773 -1;18819 -1;19830 -1;19881 -1;19962 -1;19990 -1;20580 -1;20638 -1;20581 -1;2\
    0639 -1;20776 -1;20803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04196 P002.0782;16059 P005.1803;16086 P005.1772;16602 P005.1804;16663 P005.1774;16604 P005.180\
    5;16664 P005.1776;17884 P005.1806;17911 P005.1778;17146 P005.1807;17216 P005.1780;18759 P005.1\
    808;18812 P005.1782;18760 P005.1809;18813 P005.1784;19825 P005.1810;19876 P005.1786;17157 P005\
    .1811;17227 P005.1788;18772 P005.1812;18818 P005.1790;18773 P005.1813;18819 P005.1792;19830 P0\
    05.1814;19881 P005.1794;19962 P005.1815;19990 P005.1796;20580 P005.1816;20638 P005.1798;20581 \
    P005.1817;20639 P005.1800;20776 P005.1818;20803 P005.1802"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02736
end
end

/- ENReplay.Batches.Degree.B0043 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows02752


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1731013) 67108864, degreeTerms% "04191 1;04195 -\
    1;16324 -1;16392 -1;16602 -1;16663 -1;17712 -1;17728 -1;17884 -1;17911 -1;18318 -1;18361 -1;18\
    759 -1;18812 -1;19279 -1;19321 -1;19825 -1;19876 -1;18329 -1;18366 -1;18772 -1;18818 -1;19283 \
    -1;19325 -1;19830 -1;19881 -1;20301 -1;20349 -1;20580 -1;20638 -1;20709 -1;20746 -1;20776 -1;2\
    0803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04195 P002.0782;16324 P005.1820;16392 P005.1773;16602 P005.1804;16663 P005.1774;17712 P005.182\
    1;17728 P005.1833;17884 P005.1806;17911 P005.1778;18318 P005.1822;18361 P005.1781;18759 P005.1\
    808;18812 P005.1782;19279 P005.1823;19321 P005.1785;19825 P005.1810;19876 P005.1786;18329 P005\
    .1824;18366 P005.1789;18772 P005.1812;18818 P005.1790;19283 P005.1825;19325 P005.1793;19830 P0\
    05.1814;19881 P005.1794;20301 P005.1826;20349 P005.1797;20580 P005.1816;20638 P005.1798;20709 \
    P005.1827;20746 P005.1801;20776 P005.1818;20803 P005.1802"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At2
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (618255) 33554432, degreeTerms% "04191 1;0419\
    4 -1;16326 -1;16393 -1;16604 -1;16664 -1;17712 -1;17728 -1;17884 -1;17911 -1;18319 -1;1836\
    2 -1;18760 -1;18813 -1;19279 -1;19321 -1;19825 -1;19876 -1;18330 -1;18367 -1;18773 -1;1881\
    9 -1;19283 -1;19325 -1;19830 -1;19881 -1;20302 -1;20350 -1;20581 -1;20639 -1;20709 -1;2074\
    6 -1;20776 -1;20803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04194 P002.0782;16326 P005.1834;16393 P005.1775;16604 P005.1805;16664 P005.1776;17712 P005.182\
    1;17728 P005.1833;17884 P005.1806;17911 P005.1778;18319 P005.1830;18362 P005.1783;18760 P005.1\
    809;18813 P005.1784;19279 P005.1823;19321 P005.1785;19825 P005.1810;19876 P005.1786;18330 P005\
    .1835;18367 P005.1791;18773 P005.1813;18819 P005.1792;19283 P005.1825;19325 P005.1793;19830 P0\
    05.1814;19881 P005.1794;20302 P005.1832;20350 P005.1799;20581 P005.1817;20639 P005.1800;20709 \
    P005.1827;20746 P005.1801;20776 P005.1818;20803 P005.1802"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At3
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (722943) 33554432, degreeTerms% "04191 1;0419\
    3 -1;16800 -1;16844 -1;17146 -1;17216 -1;18318 -1;18361 -1;18759 -1;18812 -1;18319 -1;1836\
    2 -1;18760 -1;18813 -1;19279 -1;19321 -1;19825 -1;19876 -1;19912 -1;19934 -1;19962 -1;1999\
    0 -1;20301 -1;20349 -1;20580 -1;20638 -1;20302 -1;20350 -1;20581 -1;20639 -1;20709 -1;2074\
    6 -1;20776 -1;20803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04193 P002.0782;16800 P005.1829;16844 P005.1779;17146 P005.1807;17216 P005.1780;18318 P005.182\
    2;18361 P005.1781;18759 P005.1808;18812 P005.1782;18319 P005.1830;18362 P005.1783;18760 P005.1\
    809;18813 P005.1784;19279 P005.1823;19321 P005.1785;19825 P005.1810;19876 P005.1786;19912 P005\
    .1831;19934 P005.1795;19962 P005.1815;19990 P005.1796;20301 P005.1826;20349 P005.1797;20580 P0\
    05.1816;20638 P005.1798;20302 P005.1832;20350 P005.1799;20581 P005.1817;20639 P005.1800;20709 \
    P005.1827;20746 P005.1801;20776 P005.1818;20803 P005.1802"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At4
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
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1607) 8388608, degreeTerms% "04191 1;04192 \
    -1;16809 -1;16853 -1;17157 -1;17227 -1;18329 -1;18366 -1;18772 -1;18818 -1;18330 -1;18367 \
    -1;18773 -1;18819 -1;19283 -1;19325 -1;19830 -1;19881 -1;19912 -1;19934 -1;19962 -1;19990 \
    -1;20301 -1;20349 -1;20580 -1;20638 -1;20302 -1;20350 -1;20581 -1;20639 -1;20709 -1;20746 \
    -1;20776 -1;20803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04192 P002.0782;16809 P005.1836;16853 P005.1787;17157 P005.1811;17227 P005.1788;18329 P005.182\
    4;18366 P005.1789;18772 P005.1812;18818 P005.1790;18330 P005.1835;18367 P005.1791;18773 P005.1\
    813;18819 P005.1792;19283 P005.1825;19325 P005.1793;19830 P005.1814;19881 P005.1794;19912 P005\
    .1831;19934 P005.1795;19962 P005.1815;19990 P005.1796;20301 P005.1826;20349 P005.1797;20580 P0\
    05.1816;20638 P005.1798;20302 P005.1832;20350 P005.1799;20581 P005.1817;20639 P005.1800;20709 \
    P005.1827;20746 P005.1801;20776 P005.1818;20803 P005.1802"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At5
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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00591 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-955703) 33554432, degreeTerms% "00591 1;00594 -\
    1;01677 -1;01785 -1;03033 -1;03349 -1;03075 -1;03474 -1;03615 -1;03711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00594 P001.0478;01677 P002.0768;01785 P002.0769;03033 P002.0770;03349 P002.0771;03075 P002.077\
    2;03474 P002.0773;03615 P002.0822;03711 P002.0834"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00591 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-325723) 16777216, degreeTerms% "00591 1;00604 -\
    1;01534 -1;01785 -1;02794 -1;03349 -1;02933 -1;03474 -1;03522 -1;03711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00604 P001.0478;01534 P002.0776;01785 P002.0769;02794 P002.0817;03349 P002.0771;02933 P002.082\
    0;03474 P002.0773;03522 P002.0835;03711 P002.0834"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00591 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1498929) 67108864, degreeTerms% "00591 1;00593 \
    -1;02037 -1;03033 -1;02794 -1;03349 -1;03094 -1;03615 -1;03522 -1;03711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00593 P001.0478;02037 P002.0780;02794 P002.0817;03033 P002.0770;03349 P002.0771;03094 P002.078\
    1;03522 P002.0835;03615 P002.0822;03711 P002.0834"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00591 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-910081) 8388608, degreeTerms% "00591 1;0059\
    2 -1;02248 -1;03075 -1;02933 -1;03474 -1;03094 -1;03615 -1;03522 -1;03711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00592 P001.0478;02248 P002.0814;02933 P002.0820;03075 P002.0772;03474 P002.0773;03094 P002.078\
    1;03522 P002.0835;03615 P002.0822;03711 P002.0834"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01672 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-290615) 33554432, degreeTerms% "01672 1;01677 -\
    1;04203 -1;04441 -1;05801 -1;06972 -1;05815 -1;06998 -1;08527 -1;09474 -1;07390 -1;08047 -1;10\
    184 -1;10897 -1;10210 -1;10923 -1;11474 -1;11755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01677 P002.0776;04203 P002.0782;04441 P002.0783;05801 P002.0784;06972 P002.0785;05815 P002.078\
    6;06998 P002.0787;08527 P002.0815;09474 P002.0789;07390 P002.0790;08047 P002.0791;10184 P002.0\
    792;10897 P002.0793;10210 P002.0794;10923 P002.0795;11474 P002.0796;11755 P005.1851"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01672 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-470143) 33554432, degreeTerms% "01672 1;01676 -\
    1;04277 -1;04441 -1;06591 -1;06972 -1;06640 -1;06998 -1;09324 -1;09474 -1;07683 -1;08047 -1;10\
    662 -1;10897 -1;10690 -1;10923 -1;11600 -1;11755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01676 P002.0776;04277 P002.0818;04441 P002.0783;06591 P002.0799;06972 P002.0785;06640 P002.080\
    0;06998 P002.0787;09324 P002.0801;09474 P002.0789;07683 P002.0819;08047 P002.0791;10662 P002.0\
    803;10897 P002.0793;10690 P002.0804;10923 P002.0795;11600 P005.1852;11755 P005.1851"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01672 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (93693) 33554432, degreeTerms% "01672 1;0167\
    5 -1;05373 -1;05801 -1;06591 -1;06972 -1;08444 -1;08527 -1;09324 -1;09474 -1;09987 -1;1018\
    4 -1;10662 -1;10897 -1;11249 -1;11474 -1;11600 -1;11755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01675 P002.0776;05373 P002.0807;05801 P002.0784;06591 P002.0799;06972 P002.0785;08444 P002.080\
    8;08527 P002.0815;09324 P002.0801;09474 P002.0789;09987 P002.0809;10184 P002.0792;10662 P002.0\
    803;10897 P002.0793;11249 P002.0810;11474 P002.0796;11600 P005.1852;11755 P005.1851"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01672 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1153) 2097152, degreeTerms% "01672 1;01674 -1;\
    05408 -1;05815 -1;06640 -1;06998 -1;08444 -1;08527 -1;09324 -1;09474 -1;10015 -1;10210 -1;1069\
    0 -1;10923 -1;11249 -1;11474 -1;11600 -1;11755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01674 P002.0776;05408 P002.0816;05815 P002.0786;06640 P002.0800;06998 P002.0787;08444 P002.080\
    8;08527 P002.0815;09324 P002.0801;09474 P002.0789;10015 P002.0812;10210 P002.0794;10690 P002.0\
    804;10923 P002.0795;11249 P002.0810;11474 P002.0796;11600 P005.1852;11755 P005.1851"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01672 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-717405) 33554432, degreeTerms% "01672 1;01673 \
    -1;07195 -1;07390 -1;07683 -1;08047 -1;09987 -1;10184 -1;10662 -1;10897 -1;10015 -1;10210 -1;1\
    0690 -1;10923 -1;11249 -1;11474 -1;11600 -1;11755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01673 P002.0776;07195 P002.0811;07390 P002.0790;07683 P002.0819;08047 P002.0791;09987 P002.080\
    9;10184 P002.0792;10662 P002.0803;10897 P002.0793;10015 P002.0812;10210 P002.0794;10690 P002.0\
    804;10923 P002.0795;11249 P002.0810;11474 P002.0796;11600 P005.1852;11755 P005.1851"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04198 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (739) 262144, degreeTerms% "04198 1;04203 -1;160\
    13 -1;16087 -1;16394 -1;16666 -1;16396 -1;16670 -1;17729 -1;17914 -1;16855 -2;17232 -2;18368 -\
    2;18823 -2;18372 -2;18827 -2;19333 -2;19893 -2;19937 -1;19995 -1;20359 -1;20653 -1;20361 -1;20\
    655 -1;20755 -1;20804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04203 P002.0782;16013 P005.1771;16087 P005.1772;16394 P005.1773;16666 P005.1774;16396 P005.177\
    5;16670 P005.1776;17729 P005.1833;17914 P005.1778;16855 P005.1779;17232 P005.1780;18368 P005.1\
    781;18823 P005.1782;18372 P005.1783;18827 P005.1784;19333 P005.1785;19893 P005.1786;16855 P005\
    .1787;17232 P005.1788;18368 P005.1789;18823 P005.1790;18372 P005.1791;18827 P005.1792;19333 P0\
    05.1793;19893 P005.1794;19937 P005.1795;19995 P005.1796;20359 P005.1797;20653 P005.1798;20361 \
    P005.1799;20655 P005.1800;20755 P005.1801;20804 P005.1802"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04198 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1053883) 67108864, degreeTerms% "04198 1;0\
    4202 -1;16061 -1;16087 -1;16606 -1;16666 -1;16613 -1;16670 -1;17889 -1;17914 -1;17162 -2;1\
    7232 -2;18781 -2;18823 -2;18785 -2;18827 -2;19842 -2;19893 -2;19974 -1;19995 -1;20595 -1;2\
    0653 -1;20597 -1;20655 -1;20777 -1;20804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04202 P002.0782;16061 P005.1803;16087 P005.1772;16606 P005.1804;16666 P005.1774;16613 P005.180\
    5;16670 P005.1776;17889 P005.1806;17914 P005.1778;17162 P005.1807;17232 P005.1780;18781 P005.1\
    808;18823 P005.1782;18785 P005.1809;18827 P005.1784;19842 P005.1810;19893 P005.1786;17162 P005\
    .1811;17232 P005.1788;18781 P005.1812;18823 P005.1790;18785 P005.1813;18827 P005.1792;19842 P0\
    05.1814;19893 P005.1794;19974 P005.1815;19995 P005.1796;20595 P005.1816;20653 P005.1798;20597 \
    P005.1817;20655 P005.1800;20777 P005.1818;20804 P005.1802"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04198 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-31307) 67108864, degreeTerms% "04198 1;04201 -\
    1;16327 -1;16394 -1;16606 -1;16666 -1;17714 -1;17729 -1;17889 -1;17914 -1;18333 -2;18368 -2;18\
    781 -2;18823 -2;19291 -2;19333 -2;19842 -2;19893 -2;20311 -1;20359 -1;20595 -1;20653 -1;20718 \
    -1;20755 -1;20777 -1;20804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04201 P002.0782;16327 P005.1820;16394 P005.1773;16606 P005.1804;16666 P005.1774;17714 P005.182\
    1;17729 P005.1833;17889 P005.1806;17914 P005.1778;18333 P005.1822;18368 P005.1781;18781 P005.1\
    808;18823 P005.1782;19291 P005.1823;19333 P005.1785;19842 P005.1810;19893 P005.1786;18333 P005\
    .1824;18368 P005.1789;18781 P005.1812;18823 P005.1790;19291 P005.1825;19333 P005.1793;19842 P0\
    05.1814;19893 P005.1794;20311 P005.1826;20359 P005.1797;20595 P005.1816;20653 P005.1798;20718 \
    P005.1827;20755 P005.1801;20777 P005.1818;20804 P005.1802"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02768


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04198 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-345825) 33554432, degreeTerms% "04198 1;04200 -\
    1;16332 -1;16396 -1;16613 -1;16670 -1;17714 -1;17729 -1;17889 -1;17914 -1;18337 -2;18372 -2;18\
    785 -2;18827 -2;19291 -2;19333 -2;19842 -2;19893 -2;20313 -1;20361 -1;20597 -1;20655 -1;20718 \
    -1;20755 -1;20777 -1;20804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04200 P002.0782;16332 P005.1834;16396 P005.1775;16613 P005.1805;16670 P005.1776;17714 P005.182\
    1;17729 P005.1833;17889 P005.1806;17914 P005.1778;18337 P005.1830;18372 P005.1783;18785 P005.1\
    809;18827 P005.1784;19291 P005.1823;19333 P005.1785;19842 P005.1810;19893 P005.1786;18337 P005\
    .1835;18372 P005.1791;18785 P005.1813;18827 P005.1792;19291 P005.1825;19333 P005.1793;19842 P0\
    05.1814;19893 P005.1794;20313 P005.1832;20361 P005.1799;20597 P005.1817;20655 P005.1800;20718 \
    P005.1827;20755 P005.1801;20777 P005.1818;20804 P005.1802"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At3
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04198 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (350761) 67108864, degreeTerms% "04198 1;0419\
    9 -1;16811 -1;16855 -1;17162 -1;17232 -1;18333 -1;18368 -1;18781 -1;18823 -1;18337 -1;1837\
    2 -1;18785 -1;18827 -1;19291 -1;19333 -1;19842 -1;19893 -1;19920 -1;19937 -1;19974 -1;1999\
    5 -1;20311 -1;20359 -1;20595 -1;20653 -1;20313 -1;20361 -1;20597 -1;20655 -1;20718 -1;2075\
    5 -1;20777 -1;20804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04199 P005.1828;16811 P005.1829;16855 P005.1779;17162 P005.1807;17232 P005.1780;18333 P005.182\
    2;18368 P005.1781;18781 P005.1808;18823 P005.1782;18337 P005.1830;18372 P005.1783;18785 P005.1\
    809;18827 P005.1784;19291 P005.1823;19333 P005.1785;19842 P005.1810;19893 P005.1786;19920 P005\
    .1831;19937 P005.1795;19974 P005.1815;19995 P005.1796;20311 P005.1826;20359 P005.1797;20595 P0\
    05.1816;20653 P005.1798;20313 P005.1832;20361 P005.1799;20597 P005.1817;20655 P005.1800;20718 \
    P005.1827;20755 P005.1801;20777 P005.1818;20804 P005.1802"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At4
      witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (350761) 67108864, degreeTerms% "04198 1;0419\
    9 -1;16811 -1;16855 -1;17162 -1;17232 -1;18333 -1;18368 -1;18781 -1;18823 -1;18337 -1;1837\
    2 -1;18785 -1;18827 -1;19291 -1;19333 -1;19842 -1;19893 -1;19920 -1;19937 -1;19974 -1;1999\
    5 -1;20311 -1;20359 -1;20595 -1;20653 -1;20313 -1;20361 -1;20597 -1;20655 -1;20718 -1;2075\
    5 -1;20777 -1;20804 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00620 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4225951) 67108864, degreeTerms% "00620 1;00622 \
    -1;01693 -1;01801 -1;03054 -2;03386 -2;03631 -1;03724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00622 P001.0478;01693 P002.0768;01801 P002.0769;03054 P002.0770;03386 P002.0771;03054 P002.077\
    2;03386 P002.0773;03631 P002.0774;03724 P002.0834"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00620 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-275115) 16777216, degreeTerms% "00620 1;00629 -\
    1;01551 -1;01801 -1;02828 -2;03386 -2;03538 -1;03724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00629 P001.0478;01551 P002.0776;01801 P002.0769;02828 P002.0817;03386 P002.0771;02828 P002.082\
    0;03386 P002.0773;03538 P002.0835;03724 P002.0834"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00620 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-658463) 67108864, degreeTerms% "00620 1;00621 -\
    1;02116 -1;03054 -1;02828 -1;03386 -1;03152 -1;03631 -1;03538 -1;03724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00621 P001.0604;02116 P002.0780;02828 P002.0817;03054 P002.0770;03386 P002.0771;03152 P002.078\
    1;03538 P002.0835;03631 P002.0774;03724 P002.0834"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-658463) 67108864, degreeTerms% "00620 1;00621 -\
    1;02116 -1;03054 -1;02828 -1;03386 -1;03152 -1;03631 -1;03538 -1;03724 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01689 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-494837) 16777216, degreeTerms% "01689 1;01693 -\
    1;04208 -1;04447 -1;05808 -2;06985 -2;08533 -1;09480 -1;07395 -1;08053 -1;10191 -2;10904 -2;11\
    480 -1;11760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01693 P002.0776;04208 P002.0782;04447 P002.0783;05808 P002.0784;06985 P002.0785;05808 P002.078\
    6;06985 P002.0787;08533 P002.0788;09480 P002.0789;07395 P002.0790;08053 P002.0791;10191 P002.0\
    792;10904 P002.0793;10191 P002.0794;10904 P002.0795;11480 P002.0796;11760 P005.1851"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01689 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-86857) 67108864, degreeTerms% "01689 1;0169\
    2 -1;04283 -1;04447 -1;06605 -2;06985 -2;09330 -1;09480 -1;07689 -1;08053 -1;10669 -2;1090\
    4 -2;11605 -1;11760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01692 P002.0776;04283 P002.0818;04447 P002.0783;06605 P002.0799;06985 P002.0785;06605 P002.080\
    0;06985 P002.0787;09330 P002.0801;09480 P002.0789;07689 P002.0819;08053 P002.0791;10669 P002.0\
    803;10904 P002.0793;10669 P002.0804;10904 P002.0795;11605 P005.1852;11760 P005.1851"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01689 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-422857) 67108864, degreeTerms% "01689 1;01691 -\
    1;05387 -1;05808 -1;06605 -1;06985 -1;08457 -1;08533 -1;09330 -1;09480 -1;09994 -1;10191 -1;10\
    669 -1;10904 -1;11255 -1;11480 -1;11605 -1;11760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01691 P002.0806;05387 P002.0807;05808 P002.0784;06605 P002.0799;06985 P002.0785;08457 P002.080\
    8;08533 P002.0788;09330 P002.0801;09480 P002.0789;09994 P002.0809;10191 P002.0792;10669 P002.0\
    803;10904 P002.0793;11255 P002.0810;11480 P002.0796;11605 P005.1852;11760 P005.1851"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-422857) 67108864, degreeTerms% "01689 1;01691 \
    -1;05387 -1;05808 -1;06605 -1;06985 -1;08457 -1;08533 -1;09330 -1;09480 -1;09994 -1;10191 -1;1\
    0669 -1;10904 -1;11255 -1;11480 -1;11605 -1;11760 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01689 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1285075) 67108864, degreeTerms% "01689 1;0\
    1690 -1;07201 -1;07395 -1;07689 -1;08053 -1;09994 -2;10191 -2;10669 -2;10904 -2;11255 -1;1\
    1480 -1;11605 -1;11760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01690 P002.0776;07201 P002.0811;07395 P002.0790;07689 P002.0819;08053 P002.0791;09994 P002.080\
    9;10191 P002.0792;10669 P002.0803;10904 P002.0793;09994 P002.0812;10191 P002.0794;10669 P002.0\
    804;10904 P002.0795;11255 P002.0810;11480 P002.0796;11605 P005.1852;11760 P005.1851"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04204 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1495015) 67108864, degreeTerms% "04204 1;0\
    4208 -1;16014 -1;16088 -1;16395 -2;16668 -2;17730 -1;17915 -1;16856 -2;17233 -2;18369 -4;1\
    8824 -4;19334 -2;19894 -2;19938 -1;19996 -1;20360 -2;20654 -2;20756 -1;20805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04208 P002.0782;16014 P005.1771;16088 P005.1772;16395 P005.1773;16668 P005.1774;16395 P005.177\
    5;16668 P005.1776;17730 P005.1777;17915 P005.1778;16856 P005.1779;17233 P005.1780;18369 P005.1\
    781;18824 P005.1782;18369 P005.1783;18824 P005.1784;19334 P005.1785;19894 P005.1786;16856 P005\
    .1787;17233 P005.1788;18369 P005.1789;18824 P005.1790;18369 P005.1791;18824 P005.1792;19334 P0\
    05.1793;19894 P005.1794;19938 P005.1795;19996 P005.1796;20360 P005.1797;20654 P005.1798;20360 \
    P005.1799;20654 P005.1800;20756 P005.1801;20805 P005.1802"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04204 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-260615) 33554432, degreeTerms% "04204 1;04207 \
    -1;16062 -1;16088 -1;16608 -2;16668 -2;17890 -1;17915 -1;17163 -2;17233 -2;18782 -4;18824 -4;1\
    9843 -2;19894 -2;19975 -1;19996 -1;20596 -2;20654 -2;20778 -1;20805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04207 P002.0782;16062 P005.1803;16088 P005.1772;16608 P005.1804;16668 P005.1774;16608 P005.180\
    5;16668 P005.1776;17890 P005.1806;17915 P005.1778;17163 P005.1807;17233 P005.1780;18782 P005.1\
    808;18824 P005.1782;18782 P005.1809;18824 P005.1784;19843 P005.1810;19894 P005.1786;17163 P005\
    .1811;17233 P005.1788;18782 P005.1812;18824 P005.1790;18782 P005.1813;18824 P005.1792;19843 P0\
    05.1814;19894 P005.1794;19975 P005.1815;19996 P005.1796;20596 P005.1816;20654 P005.1798;20596 \
    P005.1817;20654 P005.1800;20778 P005.1818;20805 P005.1802"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04204 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (57263) 33554432, degreeTerms% "04204 1;0420\
    6 -1;16329 -1;16395 -1;16608 -1;16668 -1;17716 -1;17730 -1;17890 -1;17915 -1;18334 -2;1836\
    9 -2;18782 -2;18824 -2;19292 -2;19334 -2;19843 -2;19894 -2;20312 -1;20360 -1;20596 -1;2065\
    4 -1;20719 -1;20756 -1;20778 -1;20805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04206 P005.1819;16329 P005.1820;16395 P005.1773;16608 P005.1804;16668 P005.1774;17716 P005.182\
    1;17730 P005.1777;17890 P005.1806;17915 P005.1778;18334 P005.1822;18369 P005.1781;18782 P005.1\
    808;18824 P005.1782;19292 P005.1823;19334 P005.1785;19843 P005.1810;19894 P005.1786;18334 P005\
    .1824;18369 P005.1789;18782 P005.1812;18824 P005.1790;19292 P005.1825;19334 P005.1793;19843 P0\
    05.1814;19894 P005.1794;20312 P005.1826;20360 P005.1797;20596 P005.1816;20654 P005.1798;20719 \
    P005.1827;20756 P005.1801;20778 P005.1818;20805 P005.1802"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask127At2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (57263) 33554432, degreeTerms% "04204 1;0420\
    6 -1;16329 -1;16395 -1;16608 -1;16668 -1;17716 -1;17730 -1;17890 -1;17915 -1;18334 -2;1836\
    9 -2;18782 -2;18824 -2;19292 -2;19334 -2;19843 -2;19894 -2;20312 -1;20360 -1;20596 -1;2065\
    4 -1;20719 -1;20756 -1;20778 -1;20805 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02784


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04204 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-123079) 67108864, degreeTerms% "04204 1;04205 -\
    1;16812 -1;16856 -1;17163 -1;17233 -1;18334 -2;18369 -2;18782 -2;18824 -2;19292 -1;19334 -1;19\
    843 -1;19894 -1;19921 -1;19938 -1;19975 -1;19996 -1;20312 -2;20360 -2;20596 -2;20654 -2;20719 \
    -1;20756 -1;20778 -1;20805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04205 P005.1828;16812 P005.1829;16856 P005.1779;17163 P005.1807;17233 P005.1780;18334 P005.182\
    2;18369 P005.1781;18782 P005.1808;18824 P005.1782;18334 P005.1830;18369 P005.1783;18782 P005.1\
    809;18824 P005.1784;19292 P005.1823;19334 P005.1785;19843 P005.1810;19894 P005.1786;19921 P005\
    .1831;19938 P005.1795;19975 P005.1815;19996 P005.1796;20312 P005.1826;20360 P005.1797;20596 P0\
    05.1816;20654 P005.1798;20312 P005.1832;20360 P005.1799;20596 P005.1817;20654 P005.1800;20719 \
    P005.1827;20756 P005.1801;20778 P005.1818;20805 P005.1802"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask127At4
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-123079) 67108864, degreeTerms% "04204 1;04205 -\
    1;16812 -1;16856 -1;17163 -1;17233 -1;18334 -2;18369 -2;18782 -2;18824 -2;19292 -1;19334 -1;19\
    843 -1;19894 -1;19921 -1;19938 -1;19975 -1;19996 -1;20312 -2;20360 -2;20596 -2;20654 -2;20719 \
    -1;20756 -1;20778 -1;20805 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00475 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (833895) 67108864, degreeTerms% "00475 1;0047\
    8 -1;01291 -1;01708 -1;02561 -1;03108 -1;02638 -1;03232 -1;03096 -1;03607 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00478 P002.0695;01291 P002.0696;02561 P002.0697;02638 P002.0698;03096 P002.0699;01708 P002.070\
    0;03108 P002.0701;03232 P002.0702;03607 P002.0703"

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
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00475 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (32973) 2097152, degreeTerms% "00475 1;00476 -1;0\
    1428 -1;01708 -1;02632 -1;03108 -1;02781 -1;03232 -1;03222 -1;03607 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00476 P002.0695;01428 P002.0704;02632 P002.0705;02781 P002.0706;03222 P002.0761;01708 P002.070\
    0;03108 P002.0701;03232 P002.0702;03607 P002.0703"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00475 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1806567) 33554432, degreeTerms% "00475 1;00487 \
    -1;01280 -1;02561 -1;02632 -1;03108 -1;01699 -1;03096 -1;03222 -1;03607 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00487 P002.0695;01280 P002.0708;01699 P002.0763;02561 P002.0697;03096 P002.0699;02632 P002.070\
    5;03222 P002.0761;03108 P002.0701;03607 P002.0703"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00475 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-578915) 33554432, degreeTerms% "00475 1;00483 -\
    1;01417 -1;02638 -1;02781 -1;03232 -1;01699 -1;03096 -1;03222 -1;03607 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00483 P002.0695;01417 P002.0710;01699 P002.0763;02638 P002.0698;03096 P002.0699;02781 P002.070\
    6;03222 P002.0761;03232 P002.0702;03607 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01419 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1350227) 8388608, degreeTerms% "01419 1;01423 -\
    1;04215 -1;04364 -1;06338 -1;06771 -1;06387 -1;06797 -1;09159 -1;09349 -1;07600 -1;07846 -1;10\
    378 -1;10709 -1;10404 -1;10723 -1;11247 -1;11472 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01423 P002.0708;04215 P002.0760;04364 P002.0712;06338 P002.0728;06771 P002.0714;06387 P002.072\
    9;06797 P002.0716;09159 P002.0730;09349 P002.0718;07600 P002.0764;07846 P002.0720;10378 P002.0\
    732;10709 P002.0722;10404 P002.0748;10723 P002.0724;11247 P002.0734;11472 P002.0726"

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
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01419 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (459991) 16777216, degreeTerms% "01419 1;0142\
    8 -1;04120 -1;04364 -1;05648 -1;06771 -1;05683 -1;06797 -1;08467 -1;09349 -1;07279 -1;0784\
    6 -1;10034 -1;10709 -1;10048 -1;10723 -1;11069 -1;11472 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01428 P002.0708;04120 P002.0711;04364 P002.0712;05648 P002.0713;06771 P002.0714;05683 P002.071\
    5;06797 P002.0716;08467 P002.0717;09349 P002.0718;07279 P002.0719;07846 P002.0720;10034 P002.0\
    721;10709 P002.0722;10048 P002.0723;10723 P002.0724;11069 P002.0725;11472 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01419 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1302535) 33554432, degreeTerms% "01419 1;01422 -\
    1;05015 -1;06338 -1;05648 -1;06771 -1;07440 -1;09159 -1;08467 -1;09349 -1;09760 -1;10378 -1;10\
    034 -1;10709 -1;10957 -1;11247 -1;11069 -1;11472 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01422 P002.0708;05015 P002.0751;05648 P002.0713;06338 P002.0728;06771 P002.0714;07440 P002.073\
    6;08467 P002.0717;09159 P002.0730;09349 P002.0718;09760 P002.0737;10034 P002.0721;10378 P002.0\
    732;10709 P002.0722;10957 P002.0738;11069 P002.0725;11247 P002.0734;11472 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01419 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2451689) 33554432, degreeTerms% "01419 1;01421 \
    -1;05064 -1;06387 -1;05683 -1;06797 -1;07440 -1;09159 -1;08467 -1;09349 -1;09793 -1;10404 -1;1\
    0048 -1;10723 -1;10957 -1;11247 -1;11069 -1;11472 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01421 P002.0708;05064 P005.1766;05683 P002.0715;06387 P002.0729;06797 P002.0716;07440 P002.073\
    6;08467 P002.0717;09159 P002.0730;09349 P002.0718;09793 P002.0765;10048 P002.0723;10404 P002.0\
    748;10723 P002.0724;10957 P002.0738;11069 P002.0725;11247 P002.0734;11472 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01419 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1629909) 33554432, degreeTerms% "01419 1;0\
    1420 -1;07076 -1;07600 -1;07279 -1;07846 -1;09760 -1;10378 -1;10034 -1;10709 -1;09793 -1;1\
    0404 -1;10048 -1;10723 -1;10957 -1;11247 -1;11069 -1;11472 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01420 P002.0708;07076 P002.0741;07279 P002.0719;07600 P002.0764;07846 P002.0720;09760 P002.073\
    7;10034 P002.0721;10378 P002.0732;10709 P002.0722;09793 P002.0765;10048 P002.0723;10404 P002.0\
    748;10723 P002.0724;10957 P002.0738;11069 P002.0725;11247 P002.0734;11472 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01282 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1473259) 67108864, degreeTerms% "01282 1;0\
    1291 -1;04072 -1;04322 -1;05494 -1;06660 -1;05543 -1;06714 -1;08339 -1;09221 -1;07250 -1;0\
    7786 -1;09859 -1;10478 -1;09908 -1;10534 -1;10999 -1;11425 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01291 P002.0708;04072 P002.0711;04322 P002.0712;05494 P002.0713;06660 P002.0714;05543 P002.071\
    5;06714 P002.0716;08339 P002.0717;09221 P002.0718;07250 P002.0719;07786 P002.0720;09859 P002.0\
    721;10478 P002.0722;09908 P002.0723;10534 P002.0724;10999 P002.0725;11425 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01282 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-97427) 33554432, degreeTerms% "01282 1;01286 -\
    1;04214 -1;04322 -1;06212 -1;06660 -1;06261 -1;06714 -1;09092 -1;09221 -1;07599 -1;07786 -1;10\
    279 -1;10478 -1;10311 -1;10534 -1;11200 -1;11425 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01286 P002.0708;04214 P002.0727;04322 P002.0712;06212 P002.0728;06660 P002.0714;06261 P002.072\
    9;06714 P002.0716;09092 P005.1853;09221 P002.0718;07599 P002.0731;07786 P002.0720;10279 P002.0\
    744;10478 P002.0722;10311 P002.0733;10534 P002.0724;11200 P002.0734;11425 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01282 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (3553717) 67108864, degreeTerms% "01282 1;01285 \
    -1;04992 -1;05494 -1;06212 -1;06660 -1;07408 -1;08339 -1;09092 -1;09221 -1;09745 -1;09859 -1;1\
    0279 -1;10478 -1;10930 -1;10999 -1;11200 -1;11425 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01285 P002.0708;04992 P002.0751;05494 P002.0713;06212 P002.0728;06660 P002.0714;07408 P005.185\
    4;08339 P002.0717;09092 P005.1853;09221 P002.0718;09745 P002.0758;09859 P002.0721;10279 P002.0\
    744;10478 P002.0722;10930 P002.0738;10999 P002.0725;11200 P002.0734;11425 P002.0726"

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

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01282 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-224837) 33554432, degreeTerms% "01282 1;01284 \
    -1;05016 -1;05543 -1;06261 -1;06714 -1;07408 -1;08339 -1;09092 -1;09221 -1;09762 -1;09908 -1;1\
    0311 -1;10534 -1;10930 -1;10999 -1;11200 -1;11425 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01284 P002.0708;05016 P002.0739;05543 P002.0715;06261 P002.0729;06714 P002.0716;07408 P005.185\
    4;08339 P002.0717;09092 P005.1853;09221 P002.0718;09762 P002.0740;09908 P002.0723;10311 P002.0\
    733;10534 P002.0724;10930 P002.0738;10999 P002.0725;11200 P002.0734;11425 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01282 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (84081) 67108864, degreeTerms% "01282 1;0128\
    3 -1;07042 -1;07250 -1;07599 -1;07786 -1;09745 -1;09859 -1;10279 -1;10478 -1;09762 -1;0990\
    8 -1;10311 -1;10534 -1;10930 -1;10999 -1;11200 -1;11425 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01283 P002.0708;07042 P002.0741;07250 P002.0719;07599 P002.0731;07786 P002.0720;09745 P002.075\
    8;09859 P002.0721;10279 P002.0744;10478 P002.0722;09762 P002.0740;09908 P002.0723;10311 P002.0\
    733;10534 P002.0724;10930 P002.0738;10999 P002.0725;11200 P002.0734;11425 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02800


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1293813) 33554432, degreeTerms% "04209 1;04\
    215 -1;16032 -1;16089 -1;16933 -1;17236 -1;16948 -1;17245 -1;18865 -1;19342 -1;17117 -1;17\
    328 -1;19107 -1;19615 -1;19115 -1;19624 -1;20830 -1;20961 -1;17292 -1;17348 -1;19535 -1;19\
    645 -1;19544 -1;19654 -1;20945 -1;20991 -1;20148 -1;20428 -1;21106 -1;21155 -1;21115 -1;21\
    161 -1;21216 -1;21250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04215 P005.1855;16032 P005.1856;16089 P005.1857;16933 P005.1858;17236 P005.1859;16948 P005.186\
    0;17245 P005.1861;18865 P005.1862;19342 P005.1863;17117 P005.1864;17328 P005.1865;19107 P005.1\
    866;19615 P005.1867;19115 P005.1868;19624 P005.1869;20830 P005.1870;20961 P005.1871;17292 P005\
    .1872;17348 P005.1873;19535 P005.1874;19645 P005.1875;19544 P005.1876;19654 P005.1877;20945 P0\
    05.1878;20991 P005.1879;20148 P005.1880;20428 P005.1881;21106 P005.1882;21155 P005.1883;21115 \
    P005.1884;21161 P005.1885;21216 P005.1886;21250 P005.1887"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At0
      witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2992595) 67108864, degreeTerms% "04209 1;04\
    214 -1;16042 -1;16089 -1;16959 -1;17236 -1;16963 -1;17245 -1;18877 -1;19342 -1;17277 -1;17\
    328 -1;19505 -1;19615 -1;19514 -1;19624 -1;20931 -1;20961 -1;17131 -1;17348 -1;19128 -1;19\
    645 -1;19137 -1;19654 -1;20853 -1;20991 -1;20159 -1;20428 -1;21127 -1;21155 -1;21129 -1;21\
    161 -1;21225 -1;21250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04214 P005.1855;16042 P005.1888;16089 P005.1857;16959 P005.1889;17236 P005.1859;16963 P005.189\
    0;17245 P005.1861;18877 P005.1891;19342 P005.1863;17277 P005.1892;17328 P005.1865;19505 P005.1\
    893;19615 P005.1867;19514 P005.1894;19624 P005.1869;20931 P005.1895;20961 P005.1871;17131 P005\
    .1896;17348 P005.1873;19128 P005.1897;19645 P005.1875;19137 P005.1898;19654 P005.1877;20853 P0\
    05.1899;20991 P005.1879;20159 P005.1900;20428 P005.1881;21127 P005.1901;21155 P005.1883;21129 \
    P005.1902;21161 P005.1885;21225 P005.1903;21250 P005.1887"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At1
      witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-8136031) 67108864, degreeTerms% "04209 1;04\
    213 -1;16859 -1;16933 -1;16959 -1;17236 -1;18829 -1;18865 -1;18877 -1;19342 -1;19017 -1;19\
    107 -1;19505 -1;19615 -1;20806 -1;20830 -1;20931 -1;20961 -1;19038 -1;19535 -1;19128 -1;19\
    645 -1;20815 -1;20945 -1;20853 -1;20991 -1;21090 -1;21106 -1;21127 -1;21155 -1;21179 -1;21\
    216 -1;21225 -1;21250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04213 P005.1855;16859 P005.1904;16933 P005.1858;16959 P005.1889;17236 P005.1859;18829 P005.190\
    5;18865 P005.1862;18877 P005.1891;19342 P005.1863;19017 P005.1906;19107 P005.1866;19505 P005.1\
    893;19615 P005.1867;20806 P005.1907;20830 P005.1870;20931 P005.1895;20961 P005.1871;19038 P005\
    .1908;19535 P005.1874;19128 P005.1897;19645 P005.1875;20815 P005.1909;20945 P005.1878;20853 P0\
    05.1899;20991 P005.1879;21090 P005.1910;21106 P005.1882;21127 P005.1901;21155 P005.1883;21179 \
    P005.1911;21216 P005.1886;21225 P005.1903;21250 P005.1887"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At2
      witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (4387379) 67108864, degreeTerms% "04209 1;04212 -\
    1;16866 -1;16948 -1;16963 -1;17245 -1;18829 -1;18865 -1;18877 -1;19342 -1;19025 -1;19115 -1;19\
    514 -1;19624 -1;20806 -1;20830 -1;20931 -1;20961 -1;19047 -1;19544 -1;19137 -1;19654 -1;20815 \
    -1;20945 -1;20853 -1;20991 -1;21095 -1;21115 -1;21129 -1;21161 -1;21179 -1;21216 -1;21225 -1;2\
    1250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04212 P005.1855;16866 P005.1912;16948 P005.1860;16963 P005.1890;17245 P005.1861;18829 P005.190\
    5;18865 P005.1862;18877 P005.1891;19342 P005.1863;19025 P005.1913;19115 P005.1868;19514 P005.1\
    894;19624 P005.1869;20806 P005.1907;20830 P005.1870;20931 P005.1895;20961 P005.1871;19047 P005\
    .1914;19544 P005.1876;19137 P005.1898;19654 P005.1877;20815 P005.1909;20945 P005.1878;20853 P0\
    05.1899;20991 P005.1879;21095 P005.1915;21115 P005.1884;21129 P005.1902;21161 P005.1885;21179 \
    P005.1911;21216 P005.1886;21225 P005.1903;21250 P005.1887"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At3
      witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (2522513) 67108864, degreeTerms% "04209 1;04211 -\
    1;17014 -1;17117 -1;17277 -1;17328 -1;19017 -1;19107 -1;19505 -1;19615 -1;19025 -1;19115 -1;19\
    514 -1;19624 -1;20806 -1;20830 -1;20931 -1;20961 -1;20109 -1;20148 -1;20159 -1;20428 -1;21090 \
    -1;21106 -1;21127 -1;21155 -1;21095 -1;21115 -1;21129 -1;21161 -1;21179 -1;21216 -1;21225 -1;2\
    1250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04211 P005.1855;17014 P005.1916;17117 P005.1864;17277 P005.1892;17328 P005.1865;19017 P005.190\
    6;19107 P005.1866;19505 P005.1893;19615 P005.1867;19025 P005.1913;19115 P005.1868;19514 P005.1\
    894;19624 P005.1869;20806 P005.1907;20830 P005.1870;20931 P005.1895;20961 P005.1871;20109 P005\
    .1917;20148 P005.1880;20159 P005.1900;20428 P005.1881;21090 P005.1910;21106 P005.1882;21127 P0\
    05.1901;21155 P005.1883;21095 P005.1915;21115 P005.1884;21129 P005.1902;21161 P005.1885;21179 \
    P005.1911;21216 P005.1886;21225 P005.1903;21250 P005.1887"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At4
      witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (2748395) 67108864, degreeTerms% "04209 1;04210 -\
    1;17028 -1;17292 -1;17131 -1;17348 -1;19038 -1;19535 -1;19128 -1;19645 -1;19047 -1;19544 -1;19\
    137 -1;19654 -1;20815 -1;20945 -1;20853 -1;20991 -1;20109 -1;20148 -1;20159 -1;20428 -1;21090 \
    -1;21106 -1;21127 -1;21155 -1;21095 -1;21115 -1;21129 -1;21161 -1;21179 -1;21216 -1;21225 -1;2\
    1250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04210 P005.1855;17028 P005.1918;17292 P005.1872;17131 P005.1896;17348 P005.1873;19038 P005.190\
    8;19535 P005.1874;19128 P005.1897;19645 P005.1875;19047 P005.1914;19544 P005.1876;19137 P005.1\
    898;19654 P005.1877;20815 P005.1909;20945 P005.1878;20853 P005.1899;20991 P005.1879;20109 P005\
    .1917;20148 P005.1880;20159 P005.1900;20428 P005.1881;21090 P005.1910;21106 P005.1882;21127 P0\
    05.1901;21155 P005.1883;21095 P005.1915;21115 P005.1884;21129 P005.1902;21161 P005.1885;21179 \
    P005.1911;21216 P005.1886;21225 P005.1903;21250 P005.1887"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask246At5
      witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00506 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1715559) 33554432, degreeTerms% "00506 1;00511 \
    -1;01307 -1;01724 -1;02583 -2;03145 -2;03154 -1;03625 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00511 P002.0695;01307 P002.0708;01724 P002.0709;02583 P002.0697;03145 P002.0699;02583 P002.070\
    5;03145 P002.0707;03154 P002.0701;03625 P002.0703"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00506 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (73601) 2097152, degreeTerms% "00506 1;00508 -1;0\
    1444 -1;01724 -1;02708 -2;03145 -2;03238 -1;03625 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00508 P002.0695;01444 P002.0710;01724 P002.0709;02708 P002.0698;03145 P002.0699;02708 P002.074\
    2;03145 P002.0707;03238 P002.0766;03625 P002.0703"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00506 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1672815) 67108864, degreeTerms% "00506 1;00507 \
    -1;01338 -1;02583 -1;02708 -1;03145 -1;01731 -1;03154 -1;03238 -1;03625 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00507 P002.0743;01338 P002.0696;02583 P002.0697;02708 P002.0698;03145 P002.0699;01731 P002.076\
    7;03154 P002.0701;03238 P002.0766;03625 P002.0703"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1672815) 67108864, degreeTerms% "00506 1;00507 \
    -1;01338 -1;02583 -1;02708 -1;03145 -1;01731 -1;03154 -1;03238 -1;03625 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01437 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4817149) 33554432, degreeTerms% "01437 1;0\
    1440 -1;04221 -1;04370 -1;06352 -2;06784 -2;09165 -1;09355 -1;07606 -1;07852 -1;10385 -2;1\
    0716 -2;11253 -1;11478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01440 P002.0708;04221 P002.0760;04370 P002.0712;06352 P002.0728;06784 P002.0714;06352 P002.072\
    9;06784 P002.0716;09165 P002.0730;09355 P002.0718;07606 P002.0764;07852 P002.0720;10385 P002.0\
    732;10716 P002.0722;10385 P002.0748;10716 P002.0724;11253 P002.0734;11478 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01437 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-46457) 4194304, degreeTerms% "01437 1;0144\
    4 -1;04125 -1;04370 -1;05662 -2;06784 -2;08474 -1;09355 -1;07284 -1;07852 -1;10041 -2;1071\
    6 -2;11074 -1;11478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01444 P002.0708;04125 P002.0711;04370 P002.0712;05662 P002.0713;06784 P002.0714;05662 P002.071\
    5;06784 P002.0716;08474 P002.0717;09355 P002.0718;07284 P002.0719;07852 P002.0720;10041 P002.0\
    721;10716 P002.0722;10041 P002.0723;10716 P002.0724;11074 P002.0725;11478 P002.0726"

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
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01437 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (2687147) 67108864, degreeTerms% "01437 1;01439 \
    -1;05040 -1;06352 -1;05662 -1;06784 -1;07453 -1;09165 -1;08474 -1;09355 -1;09787 -1;10385 -1;1\
    0041 -1;10716 -1;10963 -1;11253 -1;11074 -1;11478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01439 P002.0745;05040 P002.0751;05662 P002.0713;06352 P002.0728;06784 P002.0714;07453 P002.073\
    6;08474 P002.0717;09165 P002.0730;09355 P002.0718;09787 P002.0737;10041 P002.0721;10385 P002.0\
    732;10716 P002.0722;10963 P002.0738;11074 P002.0725;11253 P002.0734;11478 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (2687147) 67108864, degreeTerms% "01437 1;01439 \
    -1;05040 -1;06352 -1;05662 -1;06784 -1;07453 -1;09165 -1;08474 -1;09355 -1;09787 -1;10385 -1;1\
    0041 -1;10716 -1;10963 -1;11253 -1;11074 -1;11478 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01437 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2276225) 67108864, degreeTerms% "01437 1;0\
    1438 -1;07082 -1;07606 -1;07284 -1;07852 -1;09787 -2;10385 -2;10041 -2;10716 -2;10963 -1;1\
    1253 -1;11074 -1;11478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01438 P002.0708;07082 P002.0741;07284 P002.0719;07606 P002.0764;07852 P002.0720;09787 P002.073\
    7;10041 P002.0721;10385 P002.0732;10716 P002.0722;09787 P002.0759;10041 P002.0723;10385 P002.0\
    748;10716 P002.0724;10963 P002.0738;11074 P002.0725;11253 P002.0734;11478 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01300 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-232885) 67108864, degreeTerms% "01300 1;01307 \
    -1;04077 -1;04328 -1;05501 -2;06673 -2;08346 -1;09227 -1;07255 -1;07792 -1;09866 -2;10485 -2;1\
    1005 -1;11431 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01307 P002.0708;04077 P002.0711;04328 P002.0712;05501 P002.0713;06673 P002.0714;05501 P002.071\
    5;06673 P002.0716;08346 P002.0717;09227 P002.0718;07255 P002.0719;07792 P002.0720;09866 P002.0\
    721;10485 P002.0722;09866 P002.0723;10485 P002.0724;11005 P002.0725;11431 P002.0726"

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

end EN.Certificate.ReplayDegreeRows.Rows02800
end
end
end
