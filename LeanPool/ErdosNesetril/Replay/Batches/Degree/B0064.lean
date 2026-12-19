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
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P004
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R001
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks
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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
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
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P026

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0064 -/
section
/- ENReplay.Batches.Degree.B0064 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04096


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01892 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-192175) 8388608, degreeTerms% "01892 1;0189\
    3 -1;06061 -1;07274 -1;12326 -1;12388 -1;09559 -2;09931 -2;12565 -2;12695 -2;12817 -1;1312\
    6 -1;12982 -1;13341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01893 P002.0921;06061 P002.0951;12326 P002.0955;07274 P002.0942;12388 P002.0931;09559 P002.094\
    9;12565 P002.0932;09931 P002.0943;12695 P002.0933;09559 P002.0952;12565 P002.0934;09931 P002.0\
    944;12695 P002.0935;12817 P002.0950;12982 P002.0936;13126 P002.0945;13341 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00972 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-48155) 67108864, degreeTerms% "00972 1;0098\
    2 -1;03866 -1;04884 -1;04193 -2;05769 -2;04680 -1;06937 -1;04891 -1;07381 -1;05791 -2;0801\
    7 -2;06961 -1;08219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00982 P001.0523;03866 P001.0538;04193 P001.0539;04193 P001.0540;04680 P001.0541;04884 P001.057\
    8;05769 P001.0543;05769 P001.0574;06937 P001.0545;04891 P001.0546;05791 P001.0547;05791 P001.0\
    575;06961 P001.0549;07381 P001.0550;08017 P001.0551;08017 P001.0552;08219 P001.0553"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00972 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-570049) 16777216, degreeTerms% "00972 1;00974 -\
    1;04780 -1;04884 -1;05570 -2;05769 -2;06737 -1;06937 -1;07271 -1;07381 -1;07817 -2;08017 -2;08\
    129 -1;08219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00974 P001.0523;04780 P001.0567;04884 P001.0578;05570 P001.0556;05769 P001.0543;05570 P001.056\
    3;05769 P001.0574;06737 P001.0557;06937 P001.0545;07271 P001.0568;07381 P001.0550;07817 P001.0\
    560;08017 P001.0551;07817 P001.0565;08017 P001.0552;08129 P001.0561;08219 P001.0553"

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

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00972 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (126165) 8388608, degreeTerms% "00972 1;00977 -1;\
    04038 -1;04193 -1;05570 -1;05769 -1;04609 -1;04680 -1;06737 -1;06937 -1;05631 -1;05791 -1;0781\
    7 -1;08017 -1;06761 -1;06961 -1;08129 -1;08219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00977 P001.0576;04038 P001.0554;04193 P001.0539;04609 P001.0555;04680 P001.0541;05570 P001.055\
    6;05769 P001.0543;06737 P001.0557;06937 P001.0545;05631 P001.0558;05791 P001.0547;06761 P001.0\
    559;06961 P001.0549;07817 P001.0560;08017 P001.0551;08129 P001.0561;08219 P001.0553"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (126165) 8388608, degreeTerms% "00972 1;00977 -1;\
    04038 -1;04193 -1;05570 -1;05769 -1;04609 -1;04680 -1;06737 -1;06937 -1;05631 -1;05791 -1;0781\
    7 -1;08017 -1;06761 -1;06961 -1;08129 -1;08219 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00972 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-632703) 16777216, degreeTerms% "00972 1;00973 -\
    1;04829 -1;04891 -1;07271 -1;07381 -1;05631 -2;05791 -2;07817 -2;08017 -2;06761 -1;06961 -1;08\
    129 -1;08219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00973 P001.0523;04829 P001.0579;04891 P001.0546;05631 P001.0558;05791 P001.0547;05631 P001.056\
    4;05791 P001.0575;06761 P001.0559;06961 P001.0549;07271 P001.0568;07381 P001.0550;07817 P001.0\
    560;08017 P001.0551;07817 P001.0565;08017 P001.0552;08129 P001.0561;08219 P001.0553"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04776 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (175495) 16777216, degreeTerms% "04776 1;0478\
    1 -1;16190 -1;16750 -1;16800 -2;18163 -2;21671 -1;21996 -1;16826 -1;21718 -1;18319 -2;2229\
    4 -2;22418 -1;24380 -1;24135 -1;24182 -1;24528 -2;24819 -2;25100 -1;25346 -1;24583 -1;2521\
    5 -1;24956 -2;25414 -2;25472 -1;25574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04781 R001.0465;16190 R001.0466;16750 R001.0467;16800 R001.0468;18163 R001.0469;16800 R001.047\
    0;18163 R001.0471;21671 R001.0472;21996 R001.0473;16826 R001.0474;21718 R001.0475;18319 R001.0\
    476;22294 R001.0477;18319 R001.0478;22294 R001.0479;22418 R001.0480;24380 R001.0481;24135 R001\
    .0529;24182 R001.0483;24528 R001.0484;24819 R001.0485;24528 R001.0486;24819 R001.0487;25100 R0\
    01.0488;25346 R001.0489;24583 R001.0490;25215 R001.0491;24956 R001.0492;25414 R001.0493;24956 \
    R001.0494;25414 R001.0495;25472 R001.0496;25574 R001.0497"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04776 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-125543) 16777216, degreeTerms% "04776 1;04780 -\
    1;16402 -1;16750 -1;18026 -2;18163 -2;21933 -1;21996 -1;21694 -1;21718 -1;22194 -2;22294 -2;24\
    332 -1;24380 -1;22085 -1;24182 -1;24764 -2;24819 -2;25317 -1;25346 -1;25169 -1;25215 -1;25378 \
    -2;25414 -2;25516 -1;25574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04780 R001.0465;16402 R001.0498;16750 R001.0467;18026 R001.0499;18163 R001.0469;18026 R001.050\
    0;18163 R001.0471;21933 R001.0501;21996 R001.0473;21694 R001.0502;21718 R001.0475;22194 R001.0\
    503;22294 R001.0477;22194 R001.0504;22294 R001.0479;24332 R001.0505;24380 R001.0481;22085 R001\
    .0506;24182 R001.0483;24764 R001.0507;24819 R001.0485;24764 R001.0508;24819 R001.0487;25317 R0\
    01.0509;25346 R001.0489;25169 R001.0510;25215 R001.0491;25378 R001.0511;25414 R001.0493;25378 \
    R001.0512;25414 R001.0495;25516 R001.0513;25574 R001.0497"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04776 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-340333) 33554432, degreeTerms% "04776 1;04779 -\
    1;16704 -1;16800 -1;18026 -1;18163 -1;21647 -1;21671 -1;21933 -1;21996 -1;18228 -1;18319 -1;22\
    194 -1;22294 -1;22340 -1;22418 -1;24332 -1;24380 -1;24492 -1;24528 -1;24764 -1;24819 -1;25061 \
    -1;25100 -1;25317 -1;25346 -1;24901 -1;24956 -1;25378 -1;25414 -1;25443 -1;25472 -1;25516 -1;2\
    5574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04779 R001.0514;16704 R001.0515;16800 R001.0468;18026 R001.0499;18163 R001.0469;21647 R001.051\
    6;21671 R001.0472;21933 R001.0501;21996 R001.0473;18228 R001.0517;18319 R001.0476;22194 R001.0\
    503;22294 R001.0477;22340 R001.0518;22418 R001.0480;24332 R001.0505;24380 R001.0481;24492 R001\
    .0519;24528 R001.0484;24764 R001.0507;24819 R001.0485;25061 R001.0520;25100 R001.0488;25317 R0\
    01.0509;25346 R001.0489;24901 R001.0521;24956 R001.0492;25378 R001.0511;25414 R001.0493;25443 \
    R001.0522;25472 R001.0496;25516 R001.0513;25574 R001.0497"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-340333) 33554432, degreeTerms% "04776 1;04779 -\
    1;16704 -1;16800 -1;18026 -1;18163 -1;21647 -1;21671 -1;21933 -1;21996 -1;18228 -1;18319 -1;22\
    194 -1;22294 -1;22340 -1;22418 -1;24332 -1;24380 -1;24492 -1;24528 -1;24764 -1;24819 -1;25061 \
    -1;25100 -1;25317 -1;25346 -1;24901 -1;24956 -1;25378 -1;25414 -1;25443 -1;25472 -1;25516 -1;2\
    5574 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04776 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-123649) 16777216, degreeTerms% "04776 1;04778 \
    -1;16733 -1;16826 -1;21694 -1;21718 -1;18228 -2;18319 -2;22194 -2;22294 -2;22340 -1;22418 -1;2\
    4332 -1;24380 -1;24554 -1;24583 -1;25169 -1;25215 -1;24901 -2;24956 -2;25378 -2;25414 -2;2544\
    3 -1;25472 -1;25516 -1;25574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04778 R001.0465;16733 R001.0523;16826 R001.0474;21694 R001.0502;21718 R001.0475;18228 R001.051\
    7;18319 R001.0476;22194 R001.0503;22294 R001.0477;18228 R001.0524;18319 R001.0478;22194 R001.0\
    504;22294 R001.0479;22340 R001.0518;22418 R001.0480;24332 R001.0505;24380 R001.0481;24554 R001\
    .0525;24583 R001.0490;25169 R001.0510;25215 R001.0491;24901 R001.0521;24956 R001.0492;25378 R0\
    01.0511;25414 R001.0493;24901 R001.0526;24956 R001.0494;25378 R001.0512;25414 R001.0495;25443 \
    R001.0522;25472 R001.0496;25516 R001.0513;25574 R001.0497"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04776 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (406799) 67108864, degreeTerms% "04776 1;04777 -\
    1;21757 -1;24135 -1;22085 -1;24182 -1;24492 -2;24528 -2;24764 -2;24819 -2;25061 -1;25100 -1;25\
    317 -1;25346 -1;24554 -1;24583 -1;25169 -1;25215 -1;24901 -2;24956 -2;25378 -2;25414 -2;25443 \
    -1;25472 -1;25516 -1;25574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04777 R001.0465;21757 R001.0527;24135 R001.0529;22085 R001.0506;24182 R001.0483;24492 R001.051\
    9;24528 R001.0484;24764 R001.0507;24819 R001.0485;24492 R001.0528;24528 R001.0486;24764 R001.0\
    508;24819 R001.0487;25061 R001.0520;25100 R001.0488;25317 R001.0509;25346 R001.0489;24554 R001\
    .0525;24583 R001.0490;25169 R001.0510;25215 R001.0491;24901 R001.0521;24956 R001.0492;25378 R0\
    01.0511;25414 R001.0493;24901 R001.0526;24956 R001.0494;25378 R001.0512;25414 R001.0495;25443 \
    R001.0522;25472 R001.0496;25516 R001.0513;25574 R001.0497"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00078 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1521411) 33554432, degreeTerms% "00078 1;0008\
    1 -1;00299 -1;00534 -1;00605 -1;00687 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00081 P001.0443;00299 P001.0477;00534 P001.0478;00605 P001.0479;00687 P001.0480"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00078 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1966985) 67108864, degreeTerms% "00078 1;0008\
    7 -1;00285 -1;00534 -1;00582 -1;00687 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00087 P001.0443;00285 P001.0481;00534 P001.0478;00582 P001.0482;00687 P001.0480"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00078 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-339331) 8388608, degreeTerms% "00078 1;00079 -\
    1;00453 -1;00605 -1;00582 -1;00687 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00079 P001.0443;00453 P001.0483;00582 P001.0482;00605 P001.0479;00687 P001.0480"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00290 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1805095) 67108864, degreeTerms% "00290 1;0030\
    0 -1;00888 -1;02433 -1;01458 -1;02802 -1;01536 -1;02940 -1;02288 -1;03351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00300 P001.0481;00888 P001.0566;01458 P001.0524;01536 P001.0525;02288 P001.0526;02433 P003.096\
    5;02802 P001.0528;02940 P001.0529;03351 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04112


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00290 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-516033) 33554432, degreeTerms% "00290 1;00291 -\
    1;01973 -1;02433 -1;02562 -1;02802 -1;02734 -1;02940 -1;03105 -1;03351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00291 P001.0481;01973 P001.0537;02433 P003.0965;02562 P001.0533;02802 P001.0528;02734 P001.053\
    6;02940 P001.0529;03105 P001.0534;03351 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00290 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1826859) 67108864, degreeTerms% "00290 1;00296 \
    -1;01116 -1;01458 -1;02562 -1;02802 -1;02044 -1;02288 -1;03105 -1;03351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00296 P001.0481;01116 P001.0531;01458 P001.0524;02044 P001.0532;02288 P001.0526;02562 P001.053\
    3;02802 P001.0528;03105 P001.0534;03351 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00290 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1156215) 67108864, degreeTerms% "00290 1;00293 \
    -1;01178 -1;01536 -1;02734 -1;02940 -1;02044 -1;02288 -1;03105 -1;03351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00293 P001.0481;01178 P001.0535;01536 P001.0525;02044 P001.0532;02288 P001.0526;02734 P001.053\
    6;02940 P001.0529;03105 P001.0534;03351 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01964 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1158715) 67108864, degreeTerms% "01964 1;01968 \
    -1;04788 -1;06167 -1;07102 -1;08808 -1;07161 -1;08871 -1;11986 -1;12106 -1;07220 -1;12340 -1;0\
    9805 -1;12592 -1;09952 -1;12716 -1;13061 -1;13367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01968 P002.0921;04788 P002.0938;06167 P002.0923;07102 P002.0939;08808 P002.0925;07161 P002.094\
    0;08871 P002.0927;11986 P002.0941;12106 P002.0929;07220 P002.0942;12340 P002.0931;09805 P002.0\
    943;12592 P002.0933;09952 P002.0944;12716 P002.0935;13061 P002.0945;13367 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01964 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-239479) 8388608, degreeTerms% "01964 1;0197\
    3 -1;04542 -1;06167 -1;06337 -1;08808 -1;06400 -1;08871 -1;09157 -1;12106 -1;12291 -1;1234\
    0 -1;12520 -1;12592 -1;12572 -1;12716 -1;13008 -1;13367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01973 P002.0921;04542 P002.0922;06167 P002.0923;06337 P002.0924;08808 P002.0925;06400 P002.092\
    6;08871 P002.0927;09157 P002.0928;12106 P002.0929;12291 P002.0955;12340 P002.0931;12520 P003.0\
    963;12592 P002.0933;12572 P002.0934;12716 P002.0935;13008 P002.0936;13367 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01964 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-579975) 67108864, degreeTerms% "01964 1;01967 -\
    1;05070 -1;07102 -1;06337 -1;08808 -1;08619 -1;11986 -1;09157 -1;12106 -1;09512 -1;09805 -1;12\
    520 -1;12592 -1;12752 -1;13061 -1;13008 -1;13367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01967 P002.0921;05070 P002.0947;06337 P002.0924;07102 P002.0939;08808 P002.0925;08619 P002.094\
    8;09157 P002.0928;11986 P002.0941;12106 P002.0929;09512 P003.0960;12520 P003.0963;09805 P002.0\
    943;12592 P002.0933;12752 P002.0950;13008 P002.0936;13061 P002.0945;13367 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01964 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-348333) 16777216, degreeTerms% "01964 1;01966 -\
    1;05210 -1;07161 -1;06400 -1;08871 -1;08619 -1;11986 -1;09157 -1;12106 -1;09580 -1;09952 -1;12\
    572 -1;12716 -1;12752 -1;13061 -1;13008 -1;13367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01966 P002.0921;05210 P002.0956;06400 P002.0926;07161 P002.0940;08871 P002.0927;08619 P002.094\
    8;09157 P002.0928;11986 P002.0941;12106 P002.0929;09580 P002.0952;12572 P002.0934;09952 P002.0\
    944;12716 P002.0935;12752 P002.0950;13008 P002.0936;13061 P002.0945;13367 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01964 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2020753) 33554432, degreeTerms% "01964 1;01965 \
    -1;06029 -1;07220 -1;12291 -1;12340 -1;09512 -1;09805 -1;12520 -1;12592 -1;09580 -1;09952 -1;1\
    2572 -1;12716 -1;12752 -1;13061 -1;13008 -1;13367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01965 P002.0921;06029 P002.0951;12291 P002.0955;07220 P002.0942;12340 P002.0931;09512 P003.096\
    0;12520 P003.0963;09805 P002.0943;12592 P002.0933;09580 P002.0952;12572 P002.0934;09952 P002.0\
    944;12716 P002.0935;12752 P002.0950;13008 P002.0936;13061 P002.0945;13367 P002.0937"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-523879) 16777216, degreeTerms% "00289 1;00299 -\
    1;00887 -1;01457 -1;01535 -1;02287 -1;02431 -1;02800 -1;02939 -1;03350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00299 P001.0481;00887 P001.0523;01457 P001.0524;01535 P001.0525;02287 P001.0526;02431 P001.052\
    7;02800 P001.0528;02939 P001.0529;03350 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (143) 524288, degreeTerms% "00289 1;00295 -1;0111\
    4 -1;01457 -1;02043 -1;02287 -1;02559 -1;02800 -1;03104 -1;03350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00295 P001.0481;01114 P001.0531;01457 P001.0524;02043 P001.0532;02287 P001.0526;02559 P001.053\
    3;02800 P001.0528;03104 P001.0534;03350 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (92789) 16777216, degreeTerms% "00289 1;0029\
    2 -1;01177 -1;01535 -1;02043 -1;02287 -1;02732 -1;02939 -1;03104 -1;03350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00292 P001.0481;01177 P001.0535;01535 P001.0525;02043 P001.0532;02287 P001.0526;02732 P001.053\
    6;02939 P001.0529;03104 P001.0534;03350 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (2071) 2097152, degreeTerms% "00289 1;00290 -1;0\
    1964 -1;02431 -1;02559 -1;02800 -1;02732 -1;02939 -1;03104 -1;03350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00290 P001.0481;01964 P001.0537;02431 P001.0527;02559 P001.0533;02800 P001.0528;02732 P001.053\
    6;02939 P001.0529;03104 P001.0534;03350 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00877 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (342413) 67108864, degreeTerms% "00877 1;00888 -\
    1;03835 -1;04855 -1;04128 -1;05689 -1;04151 -1;05742 -1;04643 -1;06857 -1;04853 -1;07326 -1;05\
    687 -1;07912 -1;05741 -1;07950 -1;06856 -1;08158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00888 P001.0523;03835 P004.1448;04128 P001.0539;04151 P001.0540;04643 P001.0541;04853 P001.054\
    2;05687 P001.0543;05741 P001.0544;06856 P001.0545;04855 R001.0533;05689 P001.0547;05742 P001.0\
    548;06857 P001.0549;07326 P001.0550;07912 P001.0551;07950 P001.0552;08158 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00877 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-298203) 67108864, degreeTerms% "00877 1;00878 \
    -1;04787 -1;04855 -1;05493 -1;05689 -1;05584 -1;05742 -1;06657 -1;06857 -1;07216 -1;07326 -1;0\
    7712 -1;07912 -1;07750 -1;07950 -1;08068 -1;08158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00878 P001.0523;04787 P001.0579;04855 R001.0533;05493 P001.0558;05689 P001.0547;05584 P001.056\
    4;05742 P001.0548;06657 P001.0559;06857 P001.0549;07216 P001.0568;07326 P001.0550;07712 P001.0\
    560;07912 P001.0551;07750 P001.0565;07950 P001.0552;08068 P001.0561;08158 P001.0553"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00877 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-188837) 16777216, degreeTerms% "00877 1;00884 \
    -1;03968 -1;04128 -1;05493 -1;05689 -1;04561 -1;04643 -1;06657 -1;06857 -1;05491 -1;05687 -1;0\
    7712 -1;07912 -1;06656 -1;06856 -1;08068 -1;08158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00884 P001.0523;03968 P001.0554;04128 P001.0539;04561 P001.0555;04643 P001.0541;05491 P001.055\
    6;05687 P001.0543;06656 P001.0557;06856 P001.0545;05493 P001.0558;05689 P001.0547;06657 P001.0\
    559;06857 P001.0549;07712 P001.0560;07912 P001.0551;08068 P001.0561;08158 P001.0553"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00877 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (400433) 67108864, degreeTerms% "00877 1;00881 -\
    1;03999 -1;04151 -1;05584 -1;05742 -1;04561 -1;04643 -1;06657 -1;06857 -1;05582 -1;05741 -1;07\
    750 -1;07950 -1;06656 -1;06856 -1;08068 -1;08158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00881 P001.0523;03999 P001.0562;04151 P001.0540;04561 P001.0555;04643 P001.0541;05582 P001.056\
    3;05741 P001.0544;06656 P001.0557;06856 P001.0545;05584 P001.0564;05742 P001.0548;06657 P001.0\
    559;06857 P001.0549;07750 P001.0565;07950 P001.0552;08068 P001.0561;08158 P001.0553"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04128


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00877 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (7667) 67108864, degreeTerms% "00877 1;00879 -1;0\
    4783 -1;04853 -1;07216 -1;07326 -1;05491 -1;05687 -1;07712 -1;07912 -1;05582 -1;05741 -1;0775\
    0 -1;07950 -1;06656 -1;06856 -1;08068 -1;08158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00879 P001.0523;04783 P001.0567;04853 P001.0542;05491 P001.0556;05687 P001.0543;05582 P001.056\
    3;05741 P001.0544;06656 P001.0557;06856 P001.0545;07216 P001.0568;07326 P001.0550;07712 P001.0\
    560;07912 P001.0551;07750 P001.0565;07950 P001.0552;08068 P001.0561;08158 P001.0553"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04782 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-49035) 4194304, degreeTerms% "04782 1;0478\
    8 -1;16191 -1;16751 -1;16791 -1;18164 -1;16802 -1;18179 -1;21672 -1;22004 -1;16815 -1;2170\
    8 -1;18298 -1;22271 -1;18322 -1;22298 -1;22404 -1;24381 -1;24139 -1;24201 -1;24516 -1;2482\
    0 -1;24530 -1;24828 -1;25101 -1;25347 -1;24570 -1;25201 -1;24941 -1;25398 -1;24958 -1;2541\
    6 -1;25457 -1;25575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04788 R001.0465;16191 R001.0466;16751 R001.0467;16791 R001.0468;18164 R001.0469;16802 R001.047\
    0;18179 R001.0471;21672 R001.0472;22004 R001.0473;16815 R001.0474;21708 R001.0475;18298 R001.0\
    476;22271 R001.0477;18322 R001.0478;22298 R001.0479;22404 R001.0480;24381 R001.0481;24139 R001\
    .0529;24201 R001.0483;24516 R001.0484;24820 R001.0485;24530 R001.0530;24828 R001.0487;25101 R0\
    01.0488;25347 R001.0489;24570 R001.0490;25201 R001.0491;24941 R001.0492;25398 R001.0493;24958 \
    R001.0494;25416 R001.0495;25457 R001.0496;25575 R001.0497"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04782 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (130897) 67108864, degreeTerms% "04782 1;0478\
    7 -1;16408 -1;16751 -1;18027 -1;18164 -1;18034 -1;18179 -1;21934 -1;22004 -1;21685 -1;2170\
    8 -1;22181 -1;22271 -1;22198 -1;22298 -1;24333 -1;24381 -1;22104 -1;24201 -1;24765 -1;2482\
    0 -1;24773 -1;24828 -1;25318 -1;25347 -1;25155 -1;25201 -1;25362 -1;25398 -1;25380 -1;2541\
    6 -1;25517 -1;25575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04787 R001.0465;16408 R001.0498;16751 R001.0467;18027 R001.0499;18164 R001.0469;18034 R001.050\
    0;18179 R001.0471;21934 R001.0501;22004 R001.0473;21685 R001.0502;21708 R001.0475;22181 R001.0\
    503;22271 R001.0477;22198 R001.0504;22298 R001.0479;24333 R001.0505;24381 R001.0481;22104 R001\
    .0506;24201 R001.0483;24765 R001.0507;24820 R001.0485;24773 R001.0508;24828 R001.0487;25318 R0\
    01.0509;25347 R001.0489;25155 R001.0510;25201 R001.0491;25362 R001.0511;25398 R001.0493;25380 \
    R001.0512;25416 R001.0495;25517 R001.0513;25575 R001.0497"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04782 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (49313) 16777216, degreeTerms% "04782 1;0478\
    6 -1;16694 -1;16791 -1;18027 -1;18164 -1;21649 -1;21672 -1;21934 -1;22004 -1;18216 -1;1829\
    8 -1;22181 -1;22271 -1;22326 -1;22404 -1;24333 -1;24381 -1;24480 -1;24516 -1;24765 -1;2482\
    0 -1;25062 -1;25101 -1;25318 -1;25347 -1;24886 -1;24941 -1;25362 -1;25398 -1;25428 -1;2545\
    7 -1;25517 -1;25575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04786 R001.0465;16694 R001.0515;16791 R001.0468;18027 R001.0499;18164 R001.0469;21649 R001.051\
    6;21672 R001.0472;21934 R001.0501;22004 R001.0473;18216 R001.0517;18298 R001.0476;22181 R001.0\
    503;22271 R001.0477;22326 R001.0518;22404 R001.0480;24333 R001.0505;24381 R001.0481;24480 R001\
    .0519;24516 R001.0484;24765 R001.0507;24820 R001.0485;25062 R001.0520;25101 R001.0488;25318 R0\
    01.0509;25347 R001.0489;24886 R001.0521;24941 R001.0492;25362 R001.0511;25398 R001.0493;25428 \
    R001.0522;25457 R001.0496;25517 R001.0513;25575 R001.0497"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04782 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (80921) 16777216, degreeTerms% "04782 1;0478\
    5 -1;16707 -1;16802 -1;18034 -1;18179 -1;21649 -1;21672 -1;21934 -1;22004 -1;18231 -1;1832\
    2 -1;22198 -1;22298 -1;22326 -1;22404 -1;24333 -1;24381 -1;24501 -1;24530 -1;24773 -1;2482\
    8 -1;25062 -1;25101 -1;25318 -1;25347 -1;24903 -1;24958 -1;25380 -1;25416 -1;25428 -1;2545\
    7 -1;25517 -1;25575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04785 R001.0465;16707 R001.0531;16802 R001.0470;18034 R001.0500;18179 R001.0471;21649 R001.051\
    6;21672 R001.0472;21934 R001.0501;22004 R001.0473;18231 R001.0524;18322 R001.0478;22198 R001.0\
    504;22298 R001.0479;22326 R001.0518;22404 R001.0480;24333 R001.0505;24381 R001.0481;24501 R001\
    .0528;24530 R001.0530;24773 R001.0508;24828 R001.0487;25062 R001.0520;25101 R001.0488;25318 R0\
    01.0509;25347 R001.0489;24903 R001.0526;24958 R001.0494;25380 R001.0512;25416 R001.0495;25428 \
    R001.0522;25457 R001.0496;25517 R001.0513;25575 R001.0497"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04782 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1633713) 67108864, degreeTerms% "04782 1;04784 -\
    1;16722 -1;16815 -1;21685 -1;21708 -1;18216 -1;18298 -1;22181 -1;22271 -1;18231 -1;18322 -1;22\
    198 -1;22298 -1;22326 -1;22404 -1;24333 -1;24381 -1;24543 -1;24570 -1;25155 -1;25201 -1;24886 \
    -1;24941 -1;25362 -1;25398 -1;24903 -1;24958 -1;25380 -1;25416 -1;25428 -1;25457 -1;25517 -1;2\
    5575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04784 R001.0465;16722 R001.0523;16815 R001.0474;21685 R001.0502;21708 R001.0475;18216 R001.051\
    7;18298 R001.0476;22181 R001.0503;22271 R001.0477;18231 R001.0524;18322 R001.0478;22198 R001.0\
    504;22298 R001.0479;22326 R001.0518;22404 R001.0480;24333 R001.0505;24381 R001.0481;24543 R001\
    .0532;24570 R001.0490;25155 R001.0510;25201 R001.0491;24886 R001.0521;24941 R001.0492;25362 R0\
    01.0511;25398 R001.0493;24903 R001.0526;24958 R001.0494;25380 R001.0512;25416 R001.0495;25428 \
    R001.0522;25457 R001.0496;25517 R001.0513;25575 R001.0497"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04782 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-757789) 16777216, degreeTerms% "04782 1;04783 -\
    1;21762 -1;24139 -1;22104 -1;24201 -1;24480 -1;24516 -1;24765 -1;24820 -1;24501 -1;24530 -1;24\
    773 -1;24828 -1;25062 -1;25101 -1;25318 -1;25347 -1;24543 -1;24570 -1;25155 -1;25201 -1;24886 \
    -1;24941 -1;25362 -1;25398 -1;24903 -1;24958 -1;25380 -1;25416 -1;25428 -1;25457 -1;25517 -1;2\
    5575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04783 R001.0465;21762 R001.0527;24139 R001.0529;22104 R001.0506;24201 R001.0483;24480 R001.051\
    9;24516 R001.0484;24765 R001.0507;24820 R001.0485;24501 R001.0528;24530 R001.0530;24773 R001.0\
    508;24828 R001.0487;25062 R001.0520;25101 R001.0488;25318 R001.0509;25347 R001.0489;24543 R001\
    .0532;24570 R001.0490;25155 R001.0510;25201 R001.0491;24886 R001.0521;24941 R001.0492;25362 R0\
    01.0511;25398 R001.0493;24903 R001.0526;24958 R001.0494;25380 R001.0512;25416 R001.0495;25428 \
    R001.0522;25457 R001.0496;25517 R001.0513;25575 R001.0497"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00106 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2493457) 33554432, degreeTerms% "00106 1;00110 \
    -1;00324 -1;00570 -2;00713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00110 P001.0443;00324 P001.0481;00570 P001.0478;00570 P001.0482;00713 P001.0480"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00106 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-4083347) 67108864, degreeTerms% "00106 1;00107 \
    -1;00379 -1;00570 -1;00641 -1;00713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00107 P001.0569;00379 P001.0477;00570 P001.0478;00641 P001.0479;00713 P001.0480"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4083347) 67108864, degreeTerms% "00106 1;00107 \
    -1;00379 -1;00570 -1;00641 -1;00713 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00318 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-253225) 33554432, degreeTerms% "00318 1;00325 \
    -1;00901 -1;02459 -1;01478 -2;02857 -2;02304 -1;03368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00325 P001.0481;00901 P001.0566;01478 P001.0524;01478 P001.0525;02304 P001.0526;02459 P003.096\
    5;02857 P001.0528;02857 P001.0570;03368 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00318 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3475143) 67108864, degreeTerms% "00318 1;0031\
    9 -1;01989 -1;02459 -1;02603 -2;02857 -2;03122 -1;03368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00319 P001.0481;01989 P001.0537;02459 P003.0965;02603 P001.0573;02857 P001.0528;02603 P001.053\
    6;02857 P001.0570;03122 P001.0534;03368 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00318 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-498401) 67108864, degreeTerms% "00318 1;00321 \
    -1;01136 -1;01478 -1;02603 -1;02857 -1;02061 -1;02304 -1;03122 -1;03368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00321 P001.0571;01136 P001.0572;01478 P001.0524;02061 P001.0532;02304 P001.0526;02603 P001.057\
    3;02857 P001.0528;03122 P001.0534;03368 P001.0530"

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

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-498401) 67108864, degreeTerms% "00318 1;00321 \
    -1;01136 -1;01478 -1;02603 -1;02857 -1;02061 -1;02304 -1;03122 -1;03368 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01982 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-89591) 2097152, degreeTerms% "01982 1;0198\
    5 -1;04794 -1;06173 -1;07115 -2;08822 -2;11992 -1;12112 -1;07225 -1;12352 -1;09826 -2;1261\
    3 -2;13067 -1;13373 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01985 P002.0921;04794 P002.0938;06173 P002.0923;07115 P002.0939;08822 P002.0925;07115 P002.094\
    0;08822 P002.0927;11992 P002.0941;12112 P002.0929;07225 P002.0942;12352 P002.0931;09826 P002.0\
    943;12613 P002.0933;09826 P002.0944;12613 P002.0935;13067 P002.0945;13373 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01982 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3590667) 67108864, degreeTerms% "01982 1;0\
    1989 -1;04547 -1;06173 -1;06358 -2;08822 -2;09170 -1;12112 -1;12302 -1;12352 -1;12534 -2;1\
    2613 -2;13014 -1;13373 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01989 P002.0921;04547 P002.0922;06173 P002.0923;06358 P002.0924;08822 P002.0925;06358 P002.092\
    6;08822 P002.0927;09170 P002.0928;12112 P002.0929;12302 P002.0955;12352 P002.0931;12534 P002.0\
    932;12613 P002.0933;12534 P002.0934;12613 P002.0935;13014 P002.0936;13373 P002.0937"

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

end EN.Certificate.ReplayDegreeRows.Rows04128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04144


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01982 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1050683) 33554432, degreeTerms% "01982 1;01984 \
    -1;05105 -1;07115 -1;06358 -1;08822 -1;08633 -1;11992 -1;09170 -1;12112 -1;09526 -1;09826 -1;1\
    2534 -1;12613 -1;12758 -1;13067 -1;13014 -1;13373 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01984 P002.0946;05105 P002.0947;06358 P002.0924;07115 P002.0939;08822 P002.0925;08633 P002.094\
    8;09170 P002.0928;11992 P002.0941;12112 P002.0929;09526 P002.0949;12534 P002.0932;09826 P002.0\
    943;12613 P002.0933;12758 P002.0950;13014 P002.0936;13067 P002.0945;13373 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1050683) 33554432, degreeTerms% "01982 1;01984 \
    -1;05105 -1;07115 -1;06358 -1;08822 -1;08633 -1;11992 -1;09170 -1;12112 -1;09526 -1;09826 -1;1\
    2534 -1;12613 -1;12758 -1;13067 -1;13014 -1;13373 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01982 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4556019) 67108864, degreeTerms% "01982 1;01983 \
    -1;06035 -1;07225 -1;12302 -1;12352 -1;09526 -2;09826 -2;12534 -2;12613 -2;12758 -1;13067 -1;1\
    3014 -1;13373 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01983 P002.0921;06035 P002.0951;12302 P002.0955;07225 P002.0942;12352 P002.0931;09526 P002.094\
    9;12534 P002.0932;09826 P002.0943;12613 P002.0933;09526 P002.0952;12534 P002.0934;09826 P002.0\
    944;12613 P002.0935;12758 P002.0950;13014 P002.0936;13067 P002.0945;13373 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00317 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (393225) 33554432, degreeTerms% "00317 1;0032\
    4 -1;00900 -1;01477 -2;02303 -1;02457 -1;02855 -2;03367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00324 P001.0481;00900 P001.0523;01477 P001.0524;01477 P001.0525;02303 P001.0526;02457 P001.052\
    7;02855 P001.0528;02855 P001.0570;03367 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00317 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (364989) 67108864, degreeTerms% "00317 1;0032\
    0 -1;01135 -1;01477 -1;02060 -1;02303 -1;02601 -1;02855 -1;03121 -1;03367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00320 P001.0571;01135 P001.0572;01477 P001.0524;02060 P001.0532;02303 P001.0526;02601 P001.057\
    3;02855 P001.0528;03121 P001.0534;03367 P001.0530"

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
noncomputable def row5 : WeightedRow := ⟨mkRat (364989) 67108864, degreeTerms% "00317 1;0032\
    0 -1;01135 -1;01477 -1;02060 -1;02303 -1;02601 -1;02855 -1;03121 -1;03367 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00317 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1180853) 33554432, degreeTerms% "00317 1;00318 \
    -1;01982 -1;02457 -1;02601 -2;02855 -2;03121 -1;03367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00318 P001.0481;01982 P001.0537;02457 P001.0527;02601 P001.0573;02855 P001.0528;02601 P001.053\
    6;02855 P001.0570;03121 P001.0534;03367 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00893 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-485557) 33554432, degreeTerms% "00893 1;00901 -\
    1;03840 -1;04866 -1;04133 -2;05708 -2;04648 -1;06864 -1;04864 -1;07332 -1;05706 -2;07918 -2;06\
    863 -1;08164 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00901 P001.0523;03840 P004.1448;04133 P001.0539;04133 P001.0540;04648 P001.0541;04864 P001.054\
    2;05706 P001.0543;05706 P001.0574;06863 P001.0545;04866 R001.0533;05708 P001.0547;05708 P001.0\
    575;06864 P001.0549;07332 P001.0550;07918 P001.0551;07918 P001.0552;08164 P001.0553"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00893 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-39539) 8388608, degreeTerms% "00893 1;00894 -1;\
    04793 -1;04866 -1;05507 -2;05708 -2;06664 -1;06864 -1;07222 -1;07332 -1;07718 -2;07918 -2;0807\
    4 -1;08164 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00894 P001.0523;04793 P001.0579;04866 R001.0533;05507 P001.0558;05708 P001.0547;05507 P001.056\
    4;05708 P001.0575;06664 P001.0559;06864 P001.0549;07222 P001.0568;07332 P001.0550;07718 P001.0\
    560;07918 P001.0551;07718 P001.0565;07918 P001.0552;08074 P001.0561;08164 P001.0553"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00893 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-5897) 67108864, degreeTerms% "00893 1;00897 -1;\
    03974 -1;04133 -1;05507 -1;05708 -1;04567 -1;04648 -1;06664 -1;06864 -1;05505 -1;05706 -1;0771\
    8 -1;07918 -1;06663 -1;06863 -1;08074 -1;08164 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00897 P001.0576;03974 P001.0554;04133 P001.0539;04567 P001.0555;04648 P001.0541;05505 P001.055\
    6;05706 P001.0543;06663 P001.0557;06863 P001.0545;05507 P001.0558;05708 P001.0547;06664 P001.0\
    559;06864 P001.0549;07718 P001.0560;07918 P001.0551;08074 P001.0561;08164 P001.0553"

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

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-5897) 67108864, degreeTerms% "00893 1;0089\
    7 -1;03974 -1;04133 -1;05507 -1;05708 -1;04567 -1;04648 -1;06664 -1;06864 -1;05505 -1;0570\
    6 -1;07718 -1;07918 -1;06663 -1;06863 -1;08074 -1;08164 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00893 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-220819) 8388608, degreeTerms% "00893 1;00895 -\
    1;04790 -1;04864 -1;07222 -1;07332 -1;05505 -2;05706 -2;07718 -2;07918 -2;06663 -1;06863 -1;08\
    074 -1;08164 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00895 P001.0523;04790 P001.0567;04864 P001.0542;05505 P001.0556;05706 P001.0543;05505 P001.056\
    3;05706 P001.0574;06663 P001.0557;06863 P001.0545;07222 P001.0568;07332 P001.0550;07718 P001.0\
    560;07918 P001.0551;07718 P001.0565;07918 P001.0552;08074 P001.0561;08164 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04789 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-349873) 67108864, degreeTerms% "04789 1;04794 \
    -1;16192 -1;16752 -1;16793 -2;18166 -2;21673 -1;22005 -1;16816 -1;21710 -1;18301 -2;22274 -2;2\
    2405 -1;24382 -1;24141 -1;24202 -1;24520 -2;24821 -2;25102 -1;25348 -1;24571 -1;25203 -1;2494\
    3 -2;25400 -2;25458 -1;25576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04794 R001.0465;16192 R001.0466;16752 R001.0467;16793 R001.0468;18166 R001.0469;16793 R001.047\
    0;18166 R001.0471;21673 R001.0472;22005 R001.0473;16816 R001.0474;21710 R001.0475;18301 R001.0\
    476;22274 R001.0477;18301 R001.0478;22274 R001.0479;22405 R001.0480;24382 R001.0481;24141 R001\
    .0529;24202 R001.0483;24520 R001.0484;24821 R001.0485;24520 R001.0486;24821 R001.0487;25102 R0\
    01.0488;25348 R001.0489;24571 R001.0490;25203 R001.0491;24943 R001.0492;25400 R001.0493;24943 \
    R001.0494;25400 R001.0495;25458 R001.0496;25576 R001.0497"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04789 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1601901) 33554432, degreeTerms% "04789 1;0\
    4793 -1;16409 -1;16752 -1;18028 -2;18166 -2;21935 -1;22005 -1;21687 -1;21710 -1;22183 -2;2\
    2274 -2;24334 -1;24382 -1;22105 -1;24202 -1;24766 -2;24821 -2;25319 -1;25348 -1;25157 -1;2\
    5203 -1;25364 -2;25400 -2;25518 -1;25576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04793 R001.0465;16409 R001.0498;16752 R001.0467;18028 R001.0499;18166 R001.0469;18028 R001.050\
    0;18166 R001.0471;21935 R001.0501;22005 R001.0473;21687 R001.0502;21710 R001.0475;22183 R001.0\
    503;22274 R001.0477;22183 R001.0504;22274 R001.0479;24334 R001.0505;24382 R001.0481;22105 R001\
    .0506;24202 R001.0483;24766 R001.0507;24821 R001.0485;24766 R001.0508;24821 R001.0487;25319 R0\
    01.0509;25348 R001.0489;25157 R001.0510;25203 R001.0491;25364 R001.0511;25400 R001.0493;25364 \
    R001.0512;25400 R001.0495;25518 R001.0513;25576 R001.0497"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04789 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2328947) 67108864, degreeTerms% "04789 1;0\
    4792 -1;16696 -1;16793 -1;18028 -1;18166 -1;21650 -1;21673 -1;21935 -1;22005 -1;18218 -1;1\
    8301 -1;22183 -1;22274 -1;22327 -1;22405 -1;24334 -1;24382 -1;24483 -1;24520 -1;24766 -1;2\
    4821 -1;25063 -1;25102 -1;25319 -1;25348 -1;24888 -1;24943 -1;25364 -1;25400 -1;25429 -1;2\
    5458 -1;25518 -1;25576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04792 R001.0514;16696 R001.0515;16793 R001.0468;18028 R001.0499;18166 R001.0469;21650 R001.051\
    6;21673 R001.0472;21935 R001.0501;22005 R001.0473;18218 R001.0517;18301 R001.0476;22183 R001.0\
    503;22274 R001.0477;22327 R001.0518;22405 R001.0480;24334 R001.0505;24382 R001.0481;24483 R001\
    .0519;24520 R001.0484;24766 R001.0507;24821 R001.0485;25063 R001.0520;25102 R001.0488;25319 R0\
    01.0509;25348 R001.0489;24888 R001.0521;24943 R001.0492;25364 R001.0511;25400 R001.0493;25429 \
    R001.0522;25458 R001.0496;25518 R001.0513;25576 R001.0497"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2328947) 67108864, degreeTerms% "04789 1;0\
    4792 -1;16696 -1;16793 -1;18028 -1;18166 -1;21650 -1;21673 -1;21935 -1;22005 -1;18218 -1;1\
    8301 -1;22183 -1;22274 -1;22327 -1;22405 -1;24334 -1;24382 -1;24483 -1;24520 -1;24766 -1;2\
    4821 -1;25063 -1;25102 -1;25319 -1;25348 -1;24888 -1;24943 -1;25364 -1;25400 -1;25429 -1;2\
    5458 -1;25518 -1;25576 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04144
end
end

/- ENReplay.Batches.Degree.B0065 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04160


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04789 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-819783) 16777216, degreeTerms% "04789 1;04791 -\
    1;16723 -1;16816 -1;21687 -1;21710 -1;18218 -2;18301 -2;22183 -2;22274 -2;22327 -1;22405 -1;24\
    334 -1;24382 -1;24544 -1;24571 -1;25157 -1;25203 -1;24888 -2;24943 -2;25364 -2;25400 -2;25429 \
    -1;25458 -1;25518 -1;25576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04791 R001.0465;16723 R001.0523;16816 R001.0474;21687 R001.0502;21710 R001.0475;18218 R001.051\
    7;18301 R001.0476;22183 R001.0503;22274 R001.0477;18218 R001.0524;18301 R001.0478;22183 R001.0\
    504;22274 R001.0479;22327 R001.0518;22405 R001.0480;24334 R001.0505;24382 R001.0481;24544 R001\
    .0532;24571 R001.0490;25157 R001.0510;25203 R001.0491;24888 R001.0521;24943 R001.0492;25364 R0\
    01.0511;25400 R001.0493;24888 R001.0526;24943 R001.0494;25364 R001.0512;25400 R001.0495;25429 \
    R001.0522;25458 R001.0496;25518 R001.0513;25576 R001.0497"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04789 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3015137) 67108864, degreeTerms% "04789 1;04790 \
    -1;21763 -1;24141 -1;22105 -1;24202 -1;24483 -2;24520 -2;24766 -2;24821 -2;25063 -1;25102 -1;2\
    5319 -1;25348 -1;24544 -1;24571 -1;25157 -1;25203 -1;24888 -2;24943 -2;25364 -2;25400 -2;2542\
    9 -1;25458 -1;25518 -1;25576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04790 R001.0465;21763 R001.0527;24141 R001.0529;22105 R001.0506;24202 R001.0483;24483 R001.051\
    9;24520 R001.0484;24766 R001.0507;24821 R001.0485;24483 R001.0528;24520 R001.0486;24766 R001.0\
    508;24821 R001.0487;25063 R001.0520;25102 R001.0488;25319 R001.0509;25348 R001.0489;24544 R001\
    .0532;24571 R001.0490;25157 R001.0510;25203 R001.0491;24888 R001.0521;24943 R001.0492;25364 R0\
    01.0511;25400 R001.0493;24888 R001.0526;24943 R001.0494;25364 R001.0512;25400 R001.0495;25429 \
    R001.0522;25458 R001.0496;25518 R001.0513;25576 R001.0497"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-389983) 33554432, degreeTerms% "00348 1;00358 -\
    1;00919 -1;01494 -1;01572 -1;02319 -1;02445 -1;02834 -1;02954 -1;03387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00358 P001.0481;00919 P001.0523;01494 P001.0524;01572 P001.0525;02319 P001.0526;02445 P001.057\
    7;02834 P001.0528;02954 P001.0570;03387 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (105829) 4194304, degreeTerms% "00348 1;00354 -1;\
    01156 -1;01494 -1;02080 -1;02319 -1;02580 -1;02834 -1;03141 -1;03387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00354 P001.0481;01156 P001.0572;01494 P001.0524;02080 P001.0532;02319 P001.0526;02580 P001.057\
    3;02834 P001.0528;03141 P001.0534;03387 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1065201) 67108864, degreeTerms% "00348 1;00351 \
    -1;01198 -1;01572 -1;02080 -1;02319 -1;02656 -1;02954 -1;03141 -1;03387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00351 P001.0481;01198 P001.0535;01572 P001.0525;02080 P001.0532;02319 P001.0526;02656 P001.053\
    6;02954 P001.0570;03141 P001.0534;03387 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (261907) 16777216, degreeTerms% "00348 1;0034\
    9 -1;01874 -1;02445 -1;02580 -1;02834 -1;02656 -1;02954 -1;03141 -1;03387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00349 P001.0481;01874 P001.0537;02445 P001.0577;02580 P001.0573;02834 P001.0528;02656 P001.053\
    6;02954 P001.0570;03141 P001.0534;03387 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00905 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1432887) 67108864, degreeTerms% "00905 1;00920 \
    -1;03844 -1;04871 -1;04139 -1;05715 -1;04162 -1;05754 -1;04653 -1;06877 -1;04859 -1;07337 -1;0\
    5699 -1;07924 -1;05748 -1;07956 -1;06869 -1;08169 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00920 P001.0523;03844 P004.1448;04139 P001.0539;04162 P001.0540;04653 P001.0541;04859 P001.057\
    8;05699 P001.0543;05748 P001.0574;06869 P001.0545;04871 R001.0533;05715 P001.0547;05754 P001.0\
    548;06877 P001.0549;07337 P001.0550;07924 P001.0551;07956 P001.0552;08169 P001.0553"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00905 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1098083) 33554432, degreeTerms% "00905 1;00906 \
    -1;04800 -1;04871 -1;05514 -1;05715 -1;05591 -1;05754 -1;06677 -1;06877 -1;07227 -1;07337 -1;0\
    7724 -1;07924 -1;07756 -1;07956 -1;08079 -1;08169 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00906 P001.0523;04800 P001.0579;04871 R001.0533;05514 P001.0558;05715 P001.0547;05591 P001.056\
    4;05754 P001.0548;06677 P001.0559;06877 P001.0549;07227 P001.0568;07337 P001.0550;07724 P001.0\
    560;07924 P001.0551;07756 P001.0565;07956 P001.0552;08079 P001.0561;08169 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00905 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-800477) 67108864, degreeTerms% "00905 1;00915 -\
    1;03980 -1;04139 -1;05514 -1;05715 -1;04572 -1;04653 -1;06677 -1;06877 -1;05498 -1;05699 -1;07\
    724 -1;07924 -1;06669 -1;06869 -1;08079 -1;08169 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00915 P001.0523;03980 P001.0554;04139 P001.0539;04572 P001.0555;04653 P001.0541;05498 P001.055\
    6;05699 P001.0543;06669 P001.0557;06869 P001.0545;05514 P001.0558;05715 P001.0547;06677 P001.0\
    559;06877 P001.0549;07724 P001.0560;07924 P001.0551;08079 P001.0561;08169 P001.0553"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00905 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1023303) 67108864, degreeTerms% "00905 1;00911 \
    -1;04005 -1;04162 -1;05591 -1;05754 -1;04572 -1;04653 -1;06677 -1;06877 -1;05547 -1;05748 -1;0\
    7756 -1;07956 -1;06669 -1;06869 -1;08079 -1;08169 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00911 P001.0523;04005 P001.0562;04162 P001.0540;04572 P001.0555;04653 P001.0541;05547 P001.056\
    3;05748 P001.0574;06669 P001.0557;06869 P001.0545;05591 P001.0564;05754 P001.0548;06677 P001.0\
    559;06877 P001.0549;07756 P001.0565;07956 P001.0552;08079 P001.0561;08169 P001.0553"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00905 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-710781) 33554432, degreeTerms% "00905 1;00908 \
    -1;04758 -1;04859 -1;07227 -1;07337 -1;05498 -1;05699 -1;07724 -1;07924 -1;05547 -1;05748 -1;0\
    7756 -1;07956 -1;06669 -1;06869 -1;08079 -1;08169 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00908 P001.0523;04758 P001.0567;04859 P001.0578;05498 P001.0556;05699 P001.0543;05547 P001.056\
    3;05748 P001.0574;06669 P001.0557;06869 P001.0545;07227 P001.0568;07337 P001.0550;07724 P001.0\
    560;07924 P001.0551;07756 P001.0565;07956 P001.0552;08079 P001.0561;08169 P001.0553"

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

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04795 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1898611) 67108864, degreeTerms% "04795 1;0\
    4801 -1;16193 -1;16754 -1;16794 -1;18167 -1;16804 -1;18180 -1;21674 -1;22006 -1;16818 -1;2\
    1711 -1;18302 -1;22275 -1;18323 -1;22299 -1;22407 -1;24383 -1;24140 -1;24203 -1;24519 -1;2\
    4822 -1;24531 -1;24829 -1;25103 -1;25349 -1;24573 -1;25204 -1;24944 -1;25401 -1;24959 -1;2\
    5417 -1;25460 -1;25577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04801 R001.0465;16193 R001.0466;16754 R001.0467;16794 R001.0468;18167 R001.0469;16804 R001.047\
    0;18180 R001.0471;21674 R001.0472;22006 R001.0473;16818 R001.0474;21711 R001.0475;18302 R001.0\
    476;22275 R001.0477;18323 R001.0478;22299 R001.0479;22407 R001.0480;24383 R001.0481;24140 R001\
    .0482;24203 R001.0483;24519 R001.0484;24822 R001.0485;24531 R001.0486;24829 R001.0487;25103 R0\
    01.0488;25349 R001.0489;24573 R001.0490;25204 R001.0491;24944 R001.0492;25401 R001.0493;24959 \
    R001.0494;25417 R001.0495;25460 R001.0496;25577 R001.0497"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04795 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-238317) 4194304, degreeTerms% "04795 1;04800 -\
    1;16410 -1;16754 -1;18029 -1;18167 -1;18035 -1;18180 -1;21936 -1;22006 -1;21688 -1;21711 -1;22\
    184 -1;22275 -1;22199 -1;22299 -1;24335 -1;24383 -1;22099 -1;24203 -1;24767 -1;24822 -1;24774 \
    -1;24829 -1;25320 -1;25349 -1;25158 -1;25204 -1;25365 -1;25401 -1;25381 -1;25417 -1;25519 -1;2\
    5577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04800 R001.0465;16410 R001.0498;16754 R001.0467;18029 R001.0499;18167 R001.0469;18035 R001.050\
    0;18180 R001.0471;21936 R001.0501;22006 R001.0473;21688 R001.0502;21711 R001.0475;22184 R001.0\
    503;22275 R001.0477;22199 R001.0504;22299 R001.0479;24335 R001.0505;24383 R001.0481;22099 R001\
    .0506;24203 R001.0483;24767 R001.0507;24822 R001.0485;24774 R001.0508;24829 R001.0487;25320 R0\
    01.0509;25349 R001.0489;25158 R001.0510;25204 R001.0491;25365 R001.0511;25401 R001.0493;25381 \
    R001.0512;25417 R001.0495;25519 R001.0513;25577 R001.0497"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04795 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (417185) 16777216, degreeTerms% "04795 1;04799 -\
    1;16697 -1;16794 -1;18029 -1;18167 -1;21651 -1;21674 -1;21936 -1;22006 -1;18219 -1;18302 -1;22\
    184 -1;22275 -1;22329 -1;22407 -1;24335 -1;24383 -1;24482 -1;24519 -1;24767 -1;24822 -1;25064 \
    -1;25103 -1;25320 -1;25349 -1;24889 -1;24944 -1;25365 -1;25401 -1;25431 -1;25460 -1;25519 -1;2\
    5577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04799 R001.0465;16697 R001.0515;16794 R001.0468;18029 R001.0499;18167 R001.0469;21651 R001.051\
    6;21674 R001.0472;21936 R001.0501;22006 R001.0473;18219 R001.0517;18302 R001.0476;22184 R001.0\
    503;22275 R001.0477;22329 R001.0518;22407 R001.0480;24335 R001.0505;24383 R001.0481;24482 R001\
    .0519;24519 R001.0484;24767 R001.0507;24822 R001.0485;25064 R001.0520;25103 R001.0488;25320 R0\
    01.0509;25349 R001.0489;24889 R001.0521;24944 R001.0492;25365 R001.0511;25401 R001.0493;25431 \
    R001.0522;25460 R001.0496;25519 R001.0513;25577 R001.0497"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04795 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-766677) 33554432, degreeTerms% "04795 1;04\
    798 -1;16708 -1;16804 -1;18035 -1;18180 -1;21651 -1;21674 -1;21936 -1;22006 -1;18232 -1;18\
    323 -1;22199 -1;22299 -1;22329 -1;22407 -1;24335 -1;24383 -1;24496 -1;24531 -1;24774 -1;24\
    829 -1;25064 -1;25103 -1;25320 -1;25349 -1;24904 -1;24959 -1;25381 -1;25417 -1;25431 -1;25\
    460 -1;25519 -1;25577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04798 R001.0465;16708 R001.0531;16804 R001.0470;18035 R001.0500;18180 R001.0471;21651 R001.051\
    6;21674 R001.0472;21936 R001.0501;22006 R001.0473;18232 R001.0524;18323 R001.0478;22199 R001.0\
    504;22299 R001.0479;22329 R001.0518;22407 R001.0480;24335 R001.0505;24383 R001.0481;24496 R001\
    .0528;24531 R001.0486;24774 R001.0508;24829 R001.0487;25064 R001.0520;25103 R001.0488;25320 R0\
    01.0509;25349 R001.0489;24904 R001.0526;24959 R001.0494;25381 R001.0512;25417 R001.0495;25431 \
    R001.0522;25460 R001.0496;25519 R001.0513;25577 R001.0497"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04795 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2774107) 33554432, degreeTerms% "04795 1;0\
    4797 -1;16725 -1;16818 -1;21688 -1;21711 -1;18219 -1;18302 -1;22184 -1;22275 -1;18232 -1;1\
    8323 -1;22199 -1;22299 -1;22329 -1;22407 -1;24335 -1;24383 -1;24545 -1;24573 -1;25158 -1;2\
    5204 -1;24889 -1;24944 -1;25365 -1;25401 -1;24904 -1;24959 -1;25381 -1;25417 -1;25431 -1;2\
    5460 -1;25519 -1;25577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04797 R001.0465;16725 R001.0523;16818 R001.0474;21688 R001.0502;21711 R001.0475;18219 R001.051\
    7;18302 R001.0476;22184 R001.0503;22275 R001.0477;18232 R001.0524;18323 R001.0478;22199 R001.0\
    504;22299 R001.0479;22329 R001.0518;22407 R001.0480;24335 R001.0505;24383 R001.0481;24545 R001\
    .0532;24573 R001.0490;25158 R001.0510;25204 R001.0491;24889 R001.0521;24944 R001.0492;25365 R0\
    01.0511;25401 R001.0493;24904 R001.0526;24959 R001.0494;25381 R001.0512;25417 R001.0495;25431 \
    R001.0522;25460 R001.0496;25519 R001.0513;25577 R001.0497"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04176


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04795 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3299049) 33554432, degreeTerms% "04795 1;04\
    796 -1;21756 -1;24140 -1;22099 -1;24203 -1;24482 -1;24519 -1;24767 -1;24822 -1;24496 -1;24\
    531 -1;24774 -1;24829 -1;25064 -1;25103 -1;25320 -1;25349 -1;24545 -1;24573 -1;25158 -1;25\
    204 -1;24889 -1;24944 -1;25365 -1;25401 -1;24904 -1;24959 -1;25381 -1;25417 -1;25431 -1;25\
    460 -1;25519 -1;25577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04796 R001.0465;21756 R001.0534;24140 R001.0482;22099 R001.0506;24203 R001.0483;24482 R001.051\
    9;24519 R001.0484;24767 R001.0507;24822 R001.0485;24496 R001.0528;24531 R001.0486;24774 R001.0\
    508;24829 R001.0487;25064 R001.0520;25103 R001.0488;25320 R001.0509;25349 R001.0489;24545 R001\
    .0532;24573 R001.0490;25158 R001.0510;25204 R001.0491;24889 R001.0521;24944 R001.0492;25365 R0\
    01.0511;25401 R001.0493;24904 R001.0526;24959 R001.0494;25381 R001.0512;25417 R001.0495;25431 \
    R001.0522;25460 R001.0496;25519 R001.0513;25577 R001.0497"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01927 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1636475) 33554432, degreeTerms% "01927 1;01931 \
    -1;04808 -1;06148 -1;07128 -1;08773 -1;07188 -1;08787 -1;11974 -1;12077 -1;07239 -1;12371 -1;0\
    9854 -1;12645 -1;09980 -1;12734 -1;13088 -1;13354 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01931 P002.0921;04808 P002.0938;06148 P002.0923;07128 P002.0939;08773 P002.0925;07188 P002.094\
    0;08787 P002.0927;11974 P002.0941;12077 P002.0929;07239 P002.0942;12371 P002.0931;09854 P002.0\
    943;12645 P002.0933;09980 P002.0944;12734 P002.0935;13088 P002.0945;13354 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01927 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-6235713) 67108864, degreeTerms% "01927 1;01936 \
    -1;04530 -1;06148 -1;06309 -1;08773 -1;06330 -1;08787 -1;09138 -1;12077 -1;12312 -1;12371 -1;1\
    2543 -1;12645 -1;12584 -1;12734 -1;12995 -1;13354 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01936 P002.0921;04530 P002.0922;06148 P002.0923;06309 P002.0924;08773 P002.0925;06330 P002.092\
    6;08787 P002.0927;09138 P002.0928;12077 P002.0929;12312 P002.0930;12371 P002.0931;12543 P003.0\
    963;12645 P002.0933;12584 P002.0954;12734 P002.0935;12995 P002.0936;13354 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01927 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-836999) 8388608, degreeTerms% "01927 1;0193\
    0 -1;05098 -1;07128 -1;06309 -1;08773 -1;08585 -1;11974 -1;09138 -1;12077 -1;09532 -1;0985\
    4 -1;12543 -1;12645 -1;12779 -1;13088 -1;12995 -1;13354 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01930 P002.0921;05098 P002.0947;06309 P002.0924;07128 P002.0939;08773 P002.0925;08585 P002.094\
    8;09138 P002.0928;11974 P002.0941;12077 P002.0929;09532 P003.0960;12543 P003.0963;09854 P002.0\
    943;12645 P002.0933;12779 P002.0950;12995 P002.0936;13088 P002.0945;13354 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01927 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1053853) 33554432, degreeTerms% "01927 1;01929 \
    -1;05203 -1;07188 -1;06330 -1;08787 -1;08585 -1;11974 -1;09138 -1;12077 -1;09599 -1;09980 -1;1\
    2584 -1;12734 -1;12779 -1;13088 -1;12995 -1;13354 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01929 P002.0921;05203 P002.0956;06330 P002.0926;07188 P002.0940;08787 P002.0927;08585 P002.094\
    8;09138 P002.0928;11974 P002.0941;12077 P002.0929;09599 P002.0952;12584 P002.0954;09980 P002.0\
    944;12734 P002.0935;12779 P002.0950;12995 P002.0936;13088 P002.0945;13354 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01927 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1450599) 33554432, degreeTerms% "01927 1;01928 \
    -1;05985 -1;07239 -1;12312 -1;12371 -1;09532 -1;09854 -1;12543 -1;12645 -1;09599 -1;09980 -1;1\
    2584 -1;12734 -1;12779 -1;13088 -1;12995 -1;13354 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01928 P002.0921;05985 P002.0951;12312 P002.0930;07239 P002.0942;12371 P002.0931;09532 P003.096\
    0;12543 P003.0963;09854 P002.0943;12645 P002.0933;09599 P002.0952;12584 P002.0954;09980 P002.0\
    944;12734 P002.0935;12779 P002.0950;12995 P002.0936;13088 P002.0945;13354 P002.0937"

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
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04802 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2056885) 67108864, degreeTerms% "04802 1;04\
    808 -1;16194 -1;16756 -1;16796 -1;18169 -1;16807 -1;18182 -1;21675 -1;22008 -1;16819 -1;21\
    714 -1;18306 -1;22280 -1;18327 -1;22304 -1;22409 -1;24388 -1;24137 -1;24192 -1;24524 -1;24\
    826 -1;24535 -1;24833 -1;25107 -1;25353 -1;24576 -1;25209 -1;24949 -1;25407 -1;24964 -1;25\
    421 -1;25465 -1;25578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04808 R001.0465;16194 R001.0466;16756 R001.0467;16796 R001.0468;18169 R001.0469;16807 R001.047\
    0;18182 R001.0471;21675 R001.0472;22008 R001.0473;16819 R001.0474;21714 R001.0475;18306 R001.0\
    476;22280 R001.0477;18327 R001.0478;22304 R001.0479;22409 R001.0480;24388 R001.0481;24137 R001\
    .0529;24192 R001.0483;24524 R001.0484;24826 R001.0485;24535 R001.0530;24833 R001.0487;25107 R0\
    01.0488;25353 R001.0489;24576 R001.0490;25209 R001.0491;24949 R001.0492;25407 R001.0493;24964 \
    R001.0494;25421 R001.0495;25465 R001.0496;25578 R001.0497"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04802 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (480925) 33554432, degreeTerms% "04802 1;0480\
    7 -1;16405 -1;16756 -1;18031 -1;18169 -1;18037 -1;18182 -1;21938 -1;22008 -1;21690 -1;2171\
    4 -1;22189 -1;22280 -1;22204 -1;22304 -1;24340 -1;24388 -1;22095 -1;24192 -1;24771 -1;2482\
    6 -1;24778 -1;24833 -1;25324 -1;25353 -1;25163 -1;25209 -1;25371 -1;25407 -1;25385 -1;2542\
    1 -1;25520 -1;25578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04807 R001.0465;16405 R001.0498;16756 R001.0467;18031 R001.0499;18169 R001.0469;18037 R001.050\
    0;18182 R001.0471;21938 R001.0501;22008 R001.0473;21690 R001.0502;21714 R001.0475;22189 R001.0\
    503;22280 R001.0477;22204 R001.0504;22304 R001.0479;24340 R001.0505;24388 R001.0481;22095 R001\
    .0506;24192 R001.0483;24771 R001.0507;24826 R001.0485;24778 R001.0508;24833 R001.0487;25324 R0\
    01.0509;25353 R001.0489;25163 R001.0510;25209 R001.0491;25371 R001.0511;25407 R001.0493;25385 \
    R001.0512;25421 R001.0495;25520 R001.0513;25578 R001.0497"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04802 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (864275) 67108864, degreeTerms% "04802 1;0480\
    6 -1;16700 -1;16796 -1;18031 -1;18169 -1;21652 -1;21675 -1;21938 -1;22008 -1;18223 -1;1830\
    6 -1;22189 -1;22280 -1;22331 -1;22409 -1;24340 -1;24388 -1;24487 -1;24524 -1;24771 -1;2482\
    6 -1;25068 -1;25107 -1;25324 -1;25353 -1;24894 -1;24949 -1;25371 -1;25407 -1;25436 -1;2546\
    5 -1;25520 -1;25578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04806 R001.0465;16700 R001.0515;16796 R001.0468;18031 R001.0499;18169 R001.0469;21652 R001.051\
    6;21675 R001.0472;21938 R001.0501;22008 R001.0473;18223 R001.0517;18306 R001.0476;22189 R001.0\
    503;22280 R001.0477;22331 R001.0518;22409 R001.0480;24340 R001.0505;24388 R001.0481;24487 R001\
    .0519;24524 R001.0484;24771 R001.0507;24826 R001.0485;25068 R001.0520;25107 R001.0488;25324 R0\
    01.0509;25353 R001.0489;24894 R001.0521;24949 R001.0492;25371 R001.0511;25407 R001.0493;25436 \
    R001.0522;25465 R001.0496;25520 R001.0513;25578 R001.0497"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04802 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3741545) 67108864, degreeTerms% "04802 1;04\
    805 -1;16711 -1;16807 -1;18037 -1;18182 -1;21652 -1;21675 -1;21938 -1;22008 -1;18236 -1;18\
    327 -1;22204 -1;22304 -1;22331 -1;22409 -1;24340 -1;24388 -1;24505 -1;24535 -1;24778 -1;24\
    833 -1;25068 -1;25107 -1;25324 -1;25353 -1;24909 -1;24964 -1;25385 -1;25421 -1;25436 -1;25\
    465 -1;25520 -1;25578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04805 R001.0465;16711 R001.0531;16807 R001.0470;18037 R001.0500;18182 R001.0471;21652 R001.051\
    6;21675 R001.0472;21938 R001.0501;22008 R001.0473;18236 R001.0524;18327 R001.0478;22204 R001.0\
    504;22304 R001.0479;22331 R001.0518;22409 R001.0480;24340 R001.0505;24388 R001.0481;24505 R001\
    .0528;24535 R001.0530;24778 R001.0508;24833 R001.0487;25068 R001.0520;25107 R001.0488;25324 R0\
    01.0509;25353 R001.0489;24909 R001.0526;24964 R001.0494;25385 R001.0512;25421 R001.0495;25436 \
    R001.0522;25465 R001.0496;25520 R001.0513;25578 R001.0497"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04802 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1556171) 33554432, degreeTerms% "04802 1;04\
    804 -1;16726 -1;16819 -1;21690 -1;21714 -1;18223 -1;18306 -1;22189 -1;22280 -1;18236 -1;18\
    327 -1;22204 -1;22304 -1;22331 -1;22409 -1;24340 -1;24388 -1;24547 -1;24576 -1;25163 -1;25\
    209 -1;24894 -1;24949 -1;25371 -1;25407 -1;24909 -1;24964 -1;25385 -1;25421 -1;25436 -1;25\
    465 -1;25520 -1;25578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04804 R001.0465;16726 R001.0523;16819 R001.0474;21690 R001.0502;21714 R001.0475;18223 R001.051\
    7;18306 R001.0476;22189 R001.0503;22280 R001.0477;18236 R001.0524;18327 R001.0478;22204 R001.0\
    504;22304 R001.0479;22331 R001.0518;22409 R001.0480;24340 R001.0505;24388 R001.0481;24547 R001\
    .0532;24576 R001.0490;25163 R001.0510;25209 R001.0491;24894 R001.0521;24949 R001.0492;25371 R0\
    01.0511;25407 R001.0493;24909 R001.0526;24964 R001.0494;25385 R001.0512;25421 R001.0495;25436 \
    R001.0522;25465 R001.0496;25520 R001.0513;25578 R001.0497"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04802 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (564919) 67108864, degreeTerms% "04802 1;04803 -\
    1;21760 -1;24137 -1;22095 -1;24192 -1;24487 -1;24524 -1;24771 -1;24826 -1;24505 -1;24535 -1;24\
    778 -1;24833 -1;25068 -1;25107 -1;25324 -1;25353 -1;24547 -1;24576 -1;25163 -1;25209 -1;24894 \
    -1;24949 -1;25371 -1;25407 -1;24909 -1;24964 -1;25385 -1;25421 -1;25436 -1;25465 -1;25520 -1;2\
    5578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04803 R001.0465;21760 R001.0527;24137 R001.0529;22095 R001.0506;24192 R001.0483;24487 R001.051\
    9;24524 R001.0484;24771 R001.0507;24826 R001.0485;24505 R001.0528;24535 R001.0530;24778 R001.0\
    508;24833 R001.0487;25068 R001.0520;25107 R001.0488;25324 R001.0509;25353 R001.0489;24547 R001\
    .0532;24576 R001.0490;25163 R001.0510;25209 R001.0491;24894 R001.0521;24949 R001.0492;25371 R0\
    01.0511;25407 R001.0493;24909 R001.0526;24964 R001.0494;25385 R001.0512;25421 R001.0495;25436 \
    R001.0522;25465 R001.0496;25520 R001.0513;25578 R001.0497"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00093 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2140605) 33554432, degreeTerms% "00093 1;0009\
    4 -1;00393 -1;00556 -1;00650 -1;00700 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00094 P001.0443;00393 P001.0483;00556 P001.0482;00650 P001.0479;00700 P001.0480"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00093 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1228027) 67108864, degreeTerms% "00093 1;0010\
    2 -1;00311 -1;00556 -1;00547 -1;00700 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00102 P001.0443;00311 P001.0481;00547 P001.0478;00556 P001.0482;00700 P001.0480"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00093 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3522607) 67108864, degreeTerms% "00093 1;0009\
    7 -1;00370 -1;00650 -1;00547 -1;00700 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00097 P001.0443;00370 P001.0477;00547 P001.0478;00650 P001.0479;00700 P001.0480"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00384 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-361927) 16777216, degreeTerms% "00384 1;00394 \
    -1;00937 -1;02474 -1;01515 -1;02899 -1;01594 -1;03016 -1;02340 -1;03459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00394 P001.0481;00937 P001.0566;01515 P001.0524;01594 P001.0525;02340 P001.0526;02474 P003.096\
    5;02899 P001.0528;03016 P001.0529;03459 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04192


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00384 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-213571) 16777216, degreeTerms% "00384 1;00385 -\
    1;02010 -1;02474 -1;02599 -1;02899 -1;02748 -1;03016 -1;03213 -1;03459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00385 P001.0481;02010 P001.0537;02474 P003.0965;02599 P001.0533;02899 P001.0528;02748 P001.058\
    1;03016 P001.0529;03213 P001.0534;03459 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00384 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3757) 262144, degreeTerms% "00384 1;00390 -1;01\
    132 -1;01515 -1;02599 -1;02899 -1;02102 -1;02340 -1;03213 -1;03459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00390 P001.0481;01132 P001.0531;01515 P001.0524;02102 P001.0532;02340 P001.0526;02599 P001.053\
    3;02899 P001.0528;03213 P001.0534;03459 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00384 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (211911) 67108864, degreeTerms% "00384 1;0038\
    7 -1;01213 -1;01594 -1;02748 -1;03016 -1;02102 -1;02340 -1;03213 -1;03459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00387 P001.0481;01213 P001.0580;01594 P001.0525;02102 P001.0532;02340 P001.0526;02748 P001.058\
    1;03016 P001.0529;03213 P001.0534;03459 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02001 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-268487) 33554432, degreeTerms% "02001 1;02005 -\
    1;04815 -1;06187 -1;07122 -1;08836 -1;07174 -1;08885 -1;11999 -1;12130 -1;07245 -1;12358 -1;09\
    840 -1;12627 -1;09966 -1;12723 -1;13104 -1;13380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02005 P002.0921;04815 P002.0938;06187 P002.0923;07122 P002.0939;08836 P002.0925;07174 P002.094\
    0;08885 P002.0927;11999 P002.0941;12130 P002.0929;07245 P002.0942;12358 P002.0931;09840 P002.0\
    943;12627 P002.0933;09966 P002.0944;12723 P002.0935;13104 P002.0945;13380 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02001 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1620955) 33554432, degreeTerms% "02001 1;02010 \
    -1;04553 -1;06187 -1;06344 -1;08836 -1;06379 -1;08885 -1;09150 -1;12130 -1;12308 -1;12358 -1;1\
    2533 -1;12627 -1;12577 -1;12723 -1;13021 -1;13380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02010 P002.0921;04553 P002.0922;06187 P002.0923;06344 P002.0924;08836 P002.0925;06379 P002.092\
    6;08885 P002.0927;09150 P002.0928;12130 P002.0929;12308 P002.0955;12358 P002.0931;12533 P003.0\
    963;12627 P002.0933;12577 P003.0964;12723 P002.0935;13021 P002.0936;13380 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02001 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-386363) 16777216, degreeTerms% "02001 1;02004 -\
    1;05077 -1;07122 -1;06344 -1;08836 -1;08605 -1;11999 -1;09150 -1;12130 -1;09525 -1;09840 -1;12\
    533 -1;12627 -1;12795 -1;13104 -1;13021 -1;13380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02004 P002.0921;05077 P002.0947;06344 P002.0924;07122 P002.0939;08836 P002.0925;08605 P002.094\
    8;09150 P002.0928;11999 P002.0941;12130 P002.0929;09525 P003.0960;12533 P003.0963;09840 P002.0\
    943;12627 P002.0933;12795 P002.0950;13021 P002.0936;13104 P002.0945;13380 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02001 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-690847) 33554432, degreeTerms% "02001 1;02003 -\
    1;05140 -1;07174 -1;06379 -1;08885 -1;08605 -1;11999 -1;09150 -1;12130 -1;09585 -1;09966 -1;12\
    577 -1;12723 -1;12795 -1;13104 -1;13021 -1;13380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02003 P002.0921;05140 P002.0956;06379 P002.0926;07174 P002.0940;08885 P002.0927;08605 P002.094\
    8;09150 P002.0928;11999 P002.0941;12130 P002.0929;09585 P003.0962;12577 P003.0964;09966 P002.0\
    944;12723 P002.0935;12795 P002.0950;13021 P002.0936;13104 P002.0945;13380 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02001 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-257305) 67108864, degreeTerms% "02001 1;02002 -\
    1;06049 -1;07245 -1;12308 -1;12358 -1;09525 -1;09840 -1;12533 -1;12627 -1;09585 -1;09966 -1;12\
    577 -1;12723 -1;12795 -1;13104 -1;13021 -1;13380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02002 P002.0921;06049 P002.0951;12308 P002.0955;07245 P002.0942;12358 P002.0931;09525 P003.096\
    0;12533 P003.0963;09840 P002.0943;12627 P002.0933;09585 P003.0962;12577 P003.0964;09966 P002.0\
    944;12723 P002.0935;12795 P002.0950;13021 P002.0936;13104 P002.0945;13380 P002.0937"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2179515) 67108864, degreeTerms% "00383 1;00393 \
    -1;00936 -1;01514 -1;01593 -1;02339 -1;02472 -1;02897 -1;03015 -1;03458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00393 P001.0481;00936 P001.0523;01514 P001.0524;01593 P001.0525;02339 P001.0526;02472 P001.052\
    7;02897 P001.0528;03015 P001.0529;03458 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1648269) 67108864, degreeTerms% "00383 1;00389 \
    -1;01130 -1;01514 -1;02101 -1;02339 -1;02596 -1;02897 -1;03212 -1;03458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00389 P001.0481;01130 P001.0531;01514 P001.0524;02101 P001.0532;02339 P001.0526;02596 P001.053\
    3;02897 P001.0528;03212 P001.0534;03458 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (858635) 67108864, degreeTerms% "00383 1;00386 -\
    1;01211 -1;01593 -1;02101 -1;02339 -1;02745 -1;03015 -1;03212 -1;03458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00386 P001.0481;01211 P001.0580;01593 P001.0525;02101 P001.0532;02339 P001.0526;02745 P001.058\
    1;03015 P001.0529;03212 P001.0534;03458 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-5221357) 67108864, degreeTerms% "00383 1;0038\
    4 -1;02001 -1;02472 -1;02596 -1;02897 -1;02745 -1;03015 -1;03212 -1;03458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00384 P001.0481;02001 P001.0537;02472 P001.0527;02596 P001.0533;02897 P001.0528;02745 P001.058\
    1;03015 P001.0529;03212 P001.0534;03458 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00926 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (69943) 33554432, degreeTerms% "00926 1;0093\
    7 -1;03850 -1;04877 -1;04145 -1;05729 -1;04169 -1;05775 -1;04659 -1;06905 -1;04875 -1;0735\
    1 -1;05727 -1;07944 -1;05774 -1;07976 -1;06904 -1;08192 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00937 P001.0523;03850 P004.1448;04145 P001.0539;04169 P001.0540;04659 P001.0541;04875 P001.054\
    2;05727 P001.0543;05774 P001.0544;06904 P001.0545;04877 R001.0533;05729 P001.0547;05775 P001.0\
    548;06905 P001.0549;07351 P001.0550;07944 P001.0551;07976 P001.0552;08192 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00926 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-27683) 67108864, degreeTerms% "00926 1;00927 -\
    1;04814 -1;04877 -1;05528 -1;05729 -1;05605 -1;05775 -1;06705 -1;06905 -1;07241 -1;07351 -1;07\
    744 -1;07944 -1;07776 -1;07976 -1;08102 -1;08192 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00927 P001.0523;04814 P001.0579;04877 R001.0533;05528 P001.0558;05729 P001.0547;05605 P001.056\
    4;05775 P001.0548;06705 P001.0559;06905 P001.0549;07241 P001.0568;07351 P001.0550;07744 P001.0\
    560;07944 P001.0551;07776 P001.0565;07976 P001.0552;08102 P001.0561;08192 P001.0553"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00926 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (143965) 67108864, degreeTerms% "00926 1;00933 -\
    1;03987 -1;04145 -1;05528 -1;05729 -1;04579 -1;04659 -1;06705 -1;06905 -1;05526 -1;05727 -1;07\
    744 -1;07944 -1;06704 -1;06904 -1;08102 -1;08192 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00933 P001.0523;03987 P001.0554;04145 P001.0539;04579 P001.0555;04659 P001.0541;05526 P001.055\
    6;05727 P001.0543;06704 P001.0557;06904 P001.0545;05528 P001.0558;05729 P001.0547;06705 P001.0\
    559;06905 P001.0549;07744 P001.0560;07944 P001.0551;08102 P001.0561;08192 P001.0553"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00926 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-113787) 33554432, degreeTerms% "00926 1;00930 \
    -1;04012 -1;04169 -1;05605 -1;05775 -1;04579 -1;04659 -1;06705 -1;06905 -1;05603 -1;05774 -1;0\
    7776 -1;07976 -1;06704 -1;06904 -1;08102 -1;08192 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00930 P001.0523;04012 P001.0562;04169 P001.0540;04579 P001.0555;04659 P001.0541;05603 P001.056\
    3;05774 P001.0544;06704 P001.0557;06904 P001.0545;05605 P001.0564;05775 P001.0548;06705 P001.0\
    559;06905 P001.0549;07776 P001.0565;07976 P001.0552;08102 P001.0561;08192 P001.0553"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04208


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00926 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-111693) 8388608, degreeTerms% "00926 1;0092\
    8 -1;04810 -1;04875 -1;07241 -1;07351 -1;05526 -1;05727 -1;07744 -1;07944 -1;05603 -1;0577\
    4 -1;07776 -1;07976 -1;06704 -1;06904 -1;08102 -1;08192 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00928 P001.0523;04810 P001.0567;04875 P001.0542;05526 P001.0556;05727 P001.0543;05603 P001.056\
    3;05774 P001.0544;06704 P001.0557;06904 P001.0545;07241 P001.0568;07351 P001.0550;07744 P001.0\
    560;07944 P001.0551;07776 P001.0565;07976 P001.0552;08102 P001.0561;08192 P001.0553"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04809 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-461321) 67108864, degreeTerms% "04809 1;04815 -\
    1;16195 -1;16757 -1;16795 -1;18171 -1;16805 -1;18184 -1;21676 -1;22011 -1;16820 -1;21712 -1;18\
    304 -1;22277 -1;18325 -1;22301 -1;22412 -1;24389 -1;24142 -1;24205 -1;24522 -1;24827 -1;24534 \
    -1;24834 -1;25108 -1;25354 -1;24577 -1;25208 -1;24948 -1;25406 -1;24963 -1;25420 -1;25466 -1;2\
    5579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04815 R001.0465;16195 R001.0466;16757 R001.0467;16795 R001.0468;18171 R001.0469;16805 R001.047\
    0;18184 R001.0471;21676 R001.0472;22011 R001.0473;16820 R001.0474;21712 R001.0475;18304 R001.0\
    476;22277 R001.0477;18325 R001.0478;22301 R001.0479;22412 R001.0480;24389 R001.0481;24142 R001\
    .0529;24205 R001.0483;24522 R001.0484;24827 R001.0485;24534 R001.0530;24834 R001.0487;25108 R0\
    01.0488;25354 R001.0489;24577 R001.0490;25208 R001.0491;24948 R001.0492;25406 R001.0493;24963 \
    R001.0494;25420 R001.0495;25466 R001.0496;25579 R001.0497"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04809 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1049431) 67108864, degreeTerms% "04809 1;04\
    814 -1;16411 -1;16757 -1;18033 -1;18171 -1;18039 -1;18184 -1;21941 -1;22011 -1;21689 -1;21\
    712 -1;22186 -1;22277 -1;22201 -1;22301 -1;24341 -1;24389 -1;22106 -1;24205 -1;24772 -1;24\
    827 -1;24779 -1;24834 -1;25325 -1;25354 -1;25162 -1;25208 -1;25370 -1;25406 -1;25384 -1;25\
    420 -1;25521 -1;25579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04814 R001.0465;16411 R001.0498;16757 R001.0467;18033 R001.0499;18171 R001.0469;18039 R001.050\
    0;18184 R001.0471;21941 R001.0501;22011 R001.0473;21689 R001.0502;21712 R001.0475;22186 R001.0\
    503;22277 R001.0477;22201 R001.0504;22301 R001.0479;24341 R001.0505;24389 R001.0481;22106 R001\
    .0506;24205 R001.0483;24772 R001.0507;24827 R001.0485;24779 R001.0508;24834 R001.0487;25325 R0\
    01.0509;25354 R001.0489;25162 R001.0510;25208 R001.0491;25370 R001.0511;25406 R001.0493;25384 \
    R001.0512;25420 R001.0495;25521 R001.0513;25579 R001.0497"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04809 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (234257) 33554432, degreeTerms% "04809 1;0481\
    3 -1;16698 -1;16795 -1;18033 -1;18171 -1;21653 -1;21676 -1;21941 -1;22011 -1;18221 -1;1830\
    4 -1;22186 -1;22277 -1;22334 -1;22412 -1;24341 -1;24389 -1;24485 -1;24522 -1;24772 -1;2482\
    7 -1;25069 -1;25108 -1;25325 -1;25354 -1;24893 -1;24948 -1;25370 -1;25406 -1;25437 -1;2546\
    6 -1;25521 -1;25579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04813 R001.0465;16698 R001.0515;16795 R001.0468;18033 R001.0499;18171 R001.0469;21653 R001.051\
    6;21676 R001.0472;21941 R001.0501;22011 R001.0473;18221 R001.0517;18304 R001.0476;22186 R001.0\
    503;22277 R001.0477;22334 R001.0518;22412 R001.0480;24341 R001.0505;24389 R001.0481;24485 R001\
    .0519;24522 R001.0484;24772 R001.0507;24827 R001.0485;25069 R001.0520;25108 R001.0488;25325 R0\
    01.0509;25354 R001.0489;24893 R001.0521;24948 R001.0492;25370 R001.0511;25406 R001.0493;25437 \
    R001.0522;25466 R001.0496;25521 R001.0513;25579 R001.0497"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04809 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1999) 524288, degreeTerms% "04809 1;04812 -1;16\
    709 -1;16805 -1;18039 -1;18184 -1;21653 -1;21676 -1;21941 -1;22011 -1;18234 -1;18325 -1;22201 \
    -1;22301 -1;22334 -1;22412 -1;24341 -1;24389 -1;24503 -1;24534 -1;24779 -1;24834 -1;25069 -1;2\
    5108 -1;25325 -1;25354 -1;24908 -1;24963 -1;25384 -1;25420 -1;25437 -1;25466 -1;25521 -1;2557\
    9 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04812 R001.0465;16709 R001.0531;16805 R001.0470;18039 R001.0500;18184 R001.0471;21653 R001.051\
    6;21676 R001.0472;21941 R001.0501;22011 R001.0473;18234 R001.0524;18325 R001.0478;22201 R001.0\
    504;22301 R001.0479;22334 R001.0518;22412 R001.0480;24341 R001.0505;24389 R001.0481;24503 R001\
    .0528;24534 R001.0530;24779 R001.0508;24834 R001.0487;25069 R001.0520;25108 R001.0488;25325 R0\
    01.0509;25354 R001.0489;24908 R001.0526;24963 R001.0494;25384 R001.0512;25420 R001.0495;25437 \
    R001.0522;25466 R001.0496;25521 R001.0513;25579 R001.0497"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04809 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (450527) 33554432, degreeTerms% "04809 1;0481\
    1 -1;16728 -1;16820 -1;21689 -1;21712 -1;18221 -1;18304 -1;22186 -1;22277 -1;18234 -1;1832\
    5 -1;22201 -1;22301 -1;22334 -1;22412 -1;24341 -1;24389 -1;24548 -1;24577 -1;25162 -1;2520\
    8 -1;24893 -1;24948 -1;25370 -1;25406 -1;24908 -1;24963 -1;25384 -1;25420 -1;25437 -1;2546\
    6 -1;25521 -1;25579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04811 R001.0465;16728 R001.0523;16820 R001.0474;21689 R001.0502;21712 R001.0475;18221 R001.051\
    7;18304 R001.0476;22186 R001.0503;22277 R001.0477;18234 R001.0524;18325 R001.0478;22201 R001.0\
    504;22301 R001.0479;22334 R001.0518;22412 R001.0480;24341 R001.0505;24389 R001.0481;24548 R001\
    .0532;24577 R001.0490;25162 R001.0510;25208 R001.0491;24893 R001.0521;24948 R001.0492;25370 R0\
    01.0511;25406 R001.0493;24908 R001.0526;24963 R001.0494;25384 R001.0512;25420 R001.0495;25437 \
    R001.0522;25466 R001.0496;25521 R001.0513;25579 R001.0497"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04809 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-460063) 33554432, degreeTerms% "04809 1;04810 -\
    1;21764 -1;24142 -1;22106 -1;24205 -1;24485 -1;24522 -1;24772 -1;24827 -1;24503 -1;24534 -1;24\
    779 -1;24834 -1;25069 -1;25108 -1;25325 -1;25354 -1;24548 -1;24577 -1;25162 -1;25208 -1;24893 \
    -1;24948 -1;25370 -1;25406 -1;24908 -1;24963 -1;25384 -1;25420 -1;25437 -1;25466 -1;25521 -1;2\
    5579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04810 R001.0465;21764 R001.0527;24142 R001.0529;22106 R001.0506;24205 R001.0483;24485 R001.051\
    9;24522 R001.0484;24772 R001.0507;24827 R001.0485;24503 R001.0528;24534 R001.0530;24779 R001.0\
    508;24834 R001.0487;25069 R001.0520;25108 R001.0488;25325 R001.0509;25354 R001.0489;24548 R001\
    .0532;24577 R001.0490;25162 R001.0510;25208 R001.0491;24893 R001.0521;24948 R001.0492;25370 R0\
    01.0511;25406 R001.0493;24908 R001.0526;24963 R001.0494;25384 R001.0512;25420 R001.0495;25437 \
    R001.0522;25466 R001.0496;25521 R001.0513;25579 R001.0497"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00411 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-262167) 67108864, degreeTerms% "00411 1;00418 -\
    1;00952 -1;01631 -2;02368 -1;02431 -1;02939 -2;03475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00418 P001.0481;00952 P001.0523;01631 P001.0524;01631 P001.0525;02368 P001.0526;02431 P001.057\
    7;02939 P001.0528;02939 P001.0570;03475 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00411 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-84467) 67108864, degreeTerms% "00411 1;0041\
    4 -1;01253 -1;01631 -1;02160 -1;02368 -1;02635 -1;02939 -1;03229 -1;03475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00414 P001.0571;01253 P001.0572;01631 P001.0524;02160 P001.0532;02368 P001.0526;02635 P001.057\
    3;02939 P001.0528;03229 P001.0534;03475 P001.0530"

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

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-84467) 67108864, degreeTerms% "00411 1;0041\
    4 -1;01253 -1;01631 -1;02160 -1;02368 -1;02635 -1;02939 -1;03229 -1;03475 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00411 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-345069) 33554432, degreeTerms% "00411 1;00412 \
    -1;01839 -1;02431 -1;02635 -2;02939 -2;03229 -1;03475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00412 P001.0481;01839 P001.0537;02431 P001.0577;02635 P001.0573;02939 P001.0528;02635 P001.053\
    6;02939 P001.0570;03229 P001.0534;03475 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00942 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-158587) 33554432, degreeTerms% "00942 1;00953 \
    -1;03855 -1;04888 -1;04181 -2;05782 -2;04670 -1;06943 -1;04853 -1;07357 -1;05741 -2;07982 -2;0\
    6911 -1;08198 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00953 P001.0523;03855 P004.1448;04181 P001.0539;04181 P001.0540;04670 P001.0541;04853 P001.057\
    8;05741 P001.0543;05741 P001.0574;06911 P001.0545;04888 R001.0535;05782 R001.0536;05782 P001.0\
    548;06943 P001.0549;07357 P001.0550;07982 P001.0551;07982 P001.0552;08198 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00942 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1656457) 33554432, degreeTerms% "00942 1;0\
    0943 -1;04820 -1;04888 -1;05619 -2;05782 -2;06743 -1;06943 -1;07247 -1;07357 -1;07782 -2;0\
    7982 -2;08108 -1;08198 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00943 P001.0523;04820 P001.0579;04888 R001.0535;05619 P001.0558;05782 R001.0536;05619 P001.056\
    4;05782 P001.0548;06743 P001.0559;06943 P001.0549;07247 P001.0568;07357 P001.0550;07782 P001.0\
    560;07982 P001.0551;07782 P001.0565;07982 P001.0552;08108 P001.0561;08198 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00942 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (615681) 67108864, degreeTerms% "00942 1;00948 -\
    1;04024 -1;04181 -1;05619 -1;05782 -1;04597 -1;04670 -1;06743 -1;06943 -1;05540 -1;05741 -1;07\
    782 -1;07982 -1;06711 -1;06911 -1;08108 -1;08198 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00948 P001.0576;04024 P001.0554;04181 P001.0539;04597 P001.0555;04670 P001.0541;05540 P001.055\
    6;05741 P001.0543;06711 P001.0557;06911 P001.0545;05619 P001.0558;05782 R001.0536;06743 P001.0\
    559;06943 P001.0549;07782 P001.0560;07982 P001.0551;08108 P001.0561;08198 P001.0553"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (615681) 67108864, degreeTerms% "00942 1;00948 -\
    1;04024 -1;04181 -1;05619 -1;05782 -1;04597 -1;04670 -1;06743 -1;06943 -1;05540 -1;05741 -1;07\
    782 -1;07982 -1;06711 -1;06911 -1;08108 -1;08198 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00942 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-519473) 16777216, degreeTerms% "00942 1;00945 \
    -1;04752 -1;04853 -1;07247 -1;07357 -1;05540 -2;05741 -2;07782 -2;07982 -2;06711 -1;06911 -1;0\
    8108 -1;08198 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00945 P001.0523;04752 P001.0567;04853 P001.0578;05540 P001.0556;05741 P001.0543;05540 P001.056\
    3;05741 P001.0574;06711 P001.0557;06911 P001.0545;07247 P001.0568;07357 P001.0550;07782 P001.0\
    560;07982 P001.0551;07782 P001.0565;07982 P001.0552;08108 P001.0561;08198 P001.0553"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04208
end
end
end

/- ENReplay.Batches.Degree.B0066 -/
section
/- ENReplay.Batches.Degree.B0066 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04224


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04816 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-642839) 33554432, degreeTerms% "04816 1;04821 -\
    1;16196 -1;16763 -1;16808 -2;18185 -2;21678 -1;22012 -1;16827 -1;21722 -1;18328 -2;22305 -2;22\
    419 -1;24390 -1;24139 -1;24206 -1;24530 -2;24835 -2;25109 -1;25355 -1;24584 -1;25217 -1;24965 \
    -2;25422 -2;25473 -1;25580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04821 R001.0465;16196 R001.0466;16763 R001.0467;16808 R001.0468;18185 R001.0469;16808 R001.047\
    0;18185 R001.0471;21678 R001.0472;22012 R001.0473;16827 R001.0474;21722 R001.0475;18328 R001.0\
    476;22305 R001.0477;18328 R001.0478;22305 R001.0479;22419 R001.0480;24390 R001.0481;24139 R001\
    .0482;24206 R001.0483;24530 R001.0484;24835 R001.0485;24530 R001.0486;24835 R001.0487;25109 R0\
    01.0488;25355 R001.0489;24584 R001.0490;25217 R001.0491;24965 R001.0492;25422 R001.0493;24965 \
    R001.0494;25422 R001.0495;25473 R001.0496;25580 R001.0497"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04816 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2093987) 33554432, degreeTerms% "04816 1;04820 \
    -1;16412 -1;16763 -1;18040 -2;18185 -2;21942 -1;22012 -1;21697 -1;21722 -1;22205 -2;22305 -2;2\
    4342 -1;24390 -1;22097 -1;24206 -1;24780 -2;24835 -2;25326 -1;25355 -1;25171 -1;25217 -1;2538\
    6 -2;25422 -2;25522 -1;25580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04820 R001.0465;16412 R001.0498;16763 R001.0467;18040 R001.0499;18185 R001.0469;18040 R001.050\
    0;18185 R001.0471;21942 R001.0501;22012 R001.0473;21697 R001.0502;21722 R001.0475;22205 R001.0\
    503;22305 R001.0477;22205 R001.0504;22305 R001.0479;24342 R001.0505;24390 R001.0481;22097 R001\
    .0506;24206 R001.0483;24780 R001.0507;24835 R001.0485;24780 R001.0508;24835 R001.0487;25326 R0\
    01.0509;25355 R001.0489;25171 R001.0510;25217 R001.0491;25386 R001.0511;25422 R001.0493;25386 \
    R001.0512;25422 R001.0495;25522 R001.0513;25580 R001.0497"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04816 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (613057) 33554432, degreeTerms% "04816 1;0481\
    9 -1;16712 -1;16808 -1;18040 -1;18185 -1;21656 -1;21678 -1;21942 -1;22012 -1;18237 -1;1832\
    8 -1;22205 -1;22305 -1;22341 -1;22419 -1;24342 -1;24390 -1;24495 -1;24530 -1;24780 -1;2483\
    5 -1;25070 -1;25109 -1;25326 -1;25355 -1;24910 -1;24965 -1;25386 -1;25422 -1;25444 -1;2547\
    3 -1;25522 -1;25580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04819 R001.0514;16712 R001.0515;16808 R001.0468;18040 R001.0499;18185 R001.0469;21656 R001.051\
    6;21678 R001.0472;21942 R001.0501;22012 R001.0473;18237 R001.0517;18328 R001.0476;22205 R001.0\
    503;22305 R001.0477;22341 R001.0518;22419 R001.0480;24342 R001.0505;24390 R001.0481;24495 R001\
    .0519;24530 R001.0484;24780 R001.0507;24835 R001.0485;25070 R001.0520;25109 R001.0488;25326 R0\
    01.0509;25355 R001.0489;24910 R001.0521;24965 R001.0492;25386 R001.0511;25422 R001.0493;25444 \
    R001.0522;25473 R001.0496;25522 R001.0513;25580 R001.0497"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (613057) 33554432, degreeTerms% "04816 1;0481\
    9 -1;16712 -1;16808 -1;18040 -1;18185 -1;21656 -1;21678 -1;21942 -1;22012 -1;18237 -1;1832\
    8 -1;22205 -1;22305 -1;22341 -1;22419 -1;24342 -1;24390 -1;24495 -1;24530 -1;24780 -1;2483\
    5 -1;25070 -1;25109 -1;25326 -1;25355 -1;24910 -1;24965 -1;25386 -1;25422 -1;25444 -1;2547\
    3 -1;25522 -1;25580 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04816 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2767019) 33554432, degreeTerms% "04816 1;04818 \
    -1;16734 -1;16827 -1;21697 -1;21722 -1;18237 -2;18328 -2;22205 -2;22305 -2;22341 -1;22419 -1;2\
    4342 -1;24390 -1;24549 -1;24584 -1;25171 -1;25217 -1;24910 -2;24965 -2;25386 -2;25422 -2;2544\
    4 -1;25473 -1;25522 -1;25580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04818 R001.0465;16734 R001.0523;16827 R001.0474;21697 R001.0502;21722 R001.0475;18237 R001.051\
    7;18328 R001.0476;22205 R001.0503;22305 R001.0477;18237 R001.0524;18328 R001.0478;22205 R001.0\
    504;22305 R001.0479;22341 R001.0518;22419 R001.0480;24342 R001.0505;24390 R001.0481;24549 R001\
    .0532;24584 R001.0490;25171 R001.0510;25217 R001.0491;24910 R001.0521;24965 R001.0492;25386 R0\
    01.0511;25422 R001.0493;24910 R001.0526;24965 R001.0494;25386 R001.0512;25422 R001.0495;25444 \
    R001.0522;25473 R001.0496;25522 R001.0513;25580 R001.0497"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04816 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-5785675) 67108864, degreeTerms% "04816 1;04817 \
    -1;21752 -1;24139 -1;22097 -1;24206 -1;24495 -2;24530 -2;24780 -2;24835 -2;25070 -1;25109 -1;2\
    5326 -1;25355 -1;24549 -1;24584 -1;25171 -1;25217 -1;24910 -2;24965 -2;25386 -2;25422 -2;2544\
    4 -1;25473 -1;25522 -1;25580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04817 R001.0465;21752 R001.0534;24139 R001.0482;22097 R001.0506;24206 R001.0483;24495 R001.051\
    9;24530 R001.0484;24780 R001.0507;24835 R001.0485;24495 R001.0528;24530 R001.0486;24780 R001.0\
    508;24835 R001.0487;25070 R001.0520;25109 R001.0488;25326 R001.0509;25355 R001.0489;24549 R001\
    .0532;24584 R001.0490;25171 R001.0510;25217 R001.0491;24910 R001.0521;24965 R001.0492;25386 R0\
    01.0511;25422 R001.0493;24910 R001.0526;24965 R001.0494;25386 R001.0512;25422 R001.0495;25444 \
    R001.0522;25473 R001.0496;25522 R001.0513;25580 R001.0497"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04822 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2470209) 67108864, degreeTerms% "04822 1;04827 \
    -1;16198 -1;16765 -1;16810 -2;18187 -2;21679 -1;22014 -1;16828 -1;21725 -1;18332 -2;22310 -2;2\
    2421 -1;24394 -1;24137 -1;24193 -1;24535 -2;24839 -2;25112 -1;25357 -1;24587 -1;25222 -1;2497\
    0 -2;25425 -2;25475 -1;25581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04827 R001.0465;16198 R001.0466;16765 R001.0467;16810 R001.0468;18187 R001.0469;16810 R001.047\
    0;18187 R001.0471;21679 R001.0472;22014 R001.0473;16828 R001.0474;21725 R001.0475;18332 R001.0\
    476;22310 R001.0477;18332 R001.0478;22310 R001.0479;22421 R001.0480;24394 R001.0481;24137 R001\
    .0482;24193 R001.0483;24535 R001.0484;24839 R001.0485;24535 R001.0486;24839 R001.0487;25112 R0\
    01.0488;25357 R001.0489;24587 R001.0490;25222 R001.0491;24970 R001.0492;25425 R001.0493;24970 \
    R001.0494;25425 R001.0495;25475 R001.0496;25581 R001.0497"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04822 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (3377243) 67108864, degreeTerms% "04822 1;04826 -\
    1;16406 -1;16765 -1;18042 -2;18187 -2;21944 -1;22014 -1;21699 -1;21725 -1;22210 -2;22310 -2;24\
    346 -1;24394 -1;22093 -1;24193 -1;24784 -2;24839 -2;25328 -1;25357 -1;25176 -1;25222 -1;25389 \
    -2;25425 -2;25523 -1;25581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04826 R001.0465;16406 R001.0498;16765 R001.0467;18042 R001.0499;18187 R001.0469;18042 R001.050\
    0;18187 R001.0471;21944 R001.0501;22014 R001.0473;21699 R001.0502;21725 R001.0475;22210 R001.0\
    503;22310 R001.0477;22210 R001.0504;22310 R001.0479;24346 R001.0505;24394 R001.0481;22093 R001\
    .0506;24193 R001.0483;24784 R001.0507;24839 R001.0485;24784 R001.0508;24839 R001.0487;25328 R0\
    01.0509;25357 R001.0489;25176 R001.0510;25222 R001.0491;25389 R001.0511;25425 R001.0493;25389 \
    R001.0512;25425 R001.0495;25523 R001.0513;25581 R001.0497"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04822 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-391671) 67108864, degreeTerms% "04822 1;04825 -\
    1;16715 -1;16810 -1;18042 -1;18187 -1;21657 -1;21679 -1;21944 -1;22014 -1;18241 -1;18332 -1;22\
    210 -1;22310 -1;22343 -1;22421 -1;24346 -1;24394 -1;24500 -1;24535 -1;24784 -1;24839 -1;25073 \
    -1;25112 -1;25328 -1;25357 -1;24915 -1;24970 -1;25389 -1;25425 -1;25446 -1;25475 -1;25523 -1;2\
    5581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04825 R001.0514;16715 R001.0515;16810 R001.0468;18042 R001.0499;18187 R001.0469;21657 R001.051\
    6;21679 R001.0472;21944 R001.0501;22014 R001.0473;18241 R001.0517;18332 R001.0476;22210 R001.0\
    503;22310 R001.0477;22343 R001.0518;22421 R001.0480;24346 R001.0505;24394 R001.0481;24500 R001\
    .0519;24535 R001.0484;24784 R001.0507;24839 R001.0485;25073 R001.0520;25112 R001.0488;25328 R0\
    01.0509;25357 R001.0489;24915 R001.0521;24970 R001.0492;25389 R001.0511;25425 R001.0493;25446 \
    R001.0522;25475 R001.0496;25523 R001.0513;25581 R001.0497"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-391671) 67108864, degreeTerms% "04822 1;04825 -\
    1;16715 -1;16810 -1;18042 -1;18187 -1;21657 -1;21679 -1;21944 -1;22014 -1;18241 -1;18332 -1;22\
    210 -1;22310 -1;22343 -1;22421 -1;24346 -1;24394 -1;24500 -1;24535 -1;24784 -1;24839 -1;25073 \
    -1;25112 -1;25328 -1;25357 -1;24915 -1;24970 -1;25389 -1;25425 -1;25446 -1;25475 -1;25523 -1;2\
    5581 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04822 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3913265) 67108864, degreeTerms% "04822 1;0\
    4824 -1;16735 -1;16828 -1;21699 -1;21725 -1;18241 -2;18332 -2;22210 -2;22310 -2;22343 -1;2\
    2421 -1;24346 -1;24394 -1;24552 -1;24587 -1;25176 -1;25222 -1;24915 -2;24970 -2;25389 -2;2\
    5425 -2;25446 -1;25475 -1;25523 -1;25581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04824 R001.0465;16735 R001.0523;16828 R001.0474;21699 R001.0502;21725 R001.0475;18241 R001.051\
    7;18332 R001.0476;22210 R001.0503;22310 R001.0477;18241 R001.0524;18332 R001.0478;22210 R001.0\
    504;22310 R001.0479;22343 R001.0518;22421 R001.0480;24346 R001.0505;24394 R001.0481;24552 R001\
    .0532;24587 R001.0490;25176 R001.0510;25222 R001.0491;24915 R001.0521;24970 R001.0492;25389 R0\
    01.0511;25425 R001.0493;24915 R001.0526;24970 R001.0494;25389 R001.0512;25425 R001.0495;25446 \
    R001.0522;25475 R001.0496;25523 R001.0513;25581 R001.0497"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04822 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-5472291) 67108864, degreeTerms% "04822 1;0\
    4823 -1;21755 -1;24137 -1;22093 -1;24193 -1;24500 -2;24535 -2;24784 -2;24839 -2;25073 -1;2\
    5112 -1;25328 -1;25357 -1;24552 -1;24587 -1;25176 -1;25222 -1;24915 -2;24970 -2;25389 -2;2\
    5425 -2;25446 -1;25475 -1;25523 -1;25581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04823 R001.0465;21755 R001.0534;24137 R001.0482;22093 R001.0506;24193 R001.0483;24500 R001.051\
    9;24535 R001.0484;24784 R001.0507;24839 R001.0485;24500 R001.0528;24535 R001.0486;24784 R001.0\
    508;24839 R001.0487;25073 R001.0520;25112 R001.0488;25328 R001.0509;25357 R001.0489;24552 R001\
    .0532;24587 R001.0490;25176 R001.0510;25222 R001.0491;24915 R001.0521;24970 R001.0492;25389 R0\
    01.0511;25425 R001.0493;24915 R001.0526;24970 R001.0494;25389 R001.0512;25425 R001.0495;25446 \
    R001.0522;25475 R001.0496;25523 R001.0513;25581 R001.0497"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00435 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1574029) 16777216, degreeTerms% "00435 1;0044\
    2 -1;00980 -1;01651 -2;02383 -1;02488 -1;02994 -2;03503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00442 P001.0481;00980 P001.0523;01651 P001.0524;01651 P001.0525;02383 P001.0526;02488 P001.057\
    7;02994 P001.0528;02994 P001.0570;03503 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00435 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (329721) 67108864, degreeTerms% "00435 1;00438 -\
    1;01227 -1;01651 -1;02176 -1;02383 -1;02690 -1;02994 -1;03257 -1;03503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00438 P001.0571;01227 P001.0531;01651 P001.0524;02176 P001.0532;02383 P001.0526;02690 P001.057\
    3;02994 P001.0528;03257 P001.0534;03503 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (329721) 67108864, degreeTerms% "00435 1;00438 -\
    1;01227 -1;01651 -1;02176 -1;02383 -1;02690 -1;02994 -1;03257 -1;03503 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00435 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-7386271) 16777216, degreeTerms% "00435 1;0043\
    6 -1;01892 -1;02488 -1;02690 -2;02994 -2;03257 -1;03503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00436 P001.0481;01892 P001.0537;02488 P001.0577;02690 P001.0573;02994 P001.0528;02690 P001.053\
    6;02994 P001.0570;03257 P001.0534;03503 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04224
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04240


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00970 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1887001) 67108864, degreeTerms% "00970 1;00981 \
    -1;03865 -1;04893 -1;04192 -2;05793 -2;04679 -1;06962 -1;04881 -1;07380 -1;05767 -2;08016 -2;0\
    6936 -1;08218 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00981 P001.0523;03865 P004.1448;04192 P001.0539;04192 P001.0540;04679 P001.0541;04881 P001.057\
    8;05767 P001.0543;05767 P001.0574;06936 P001.0545;04893 R001.0533;05793 P001.0547;05793 P001.0\
    575;06962 P001.0549;07380 P001.0550;08016 P001.0551;08016 P001.0552;08218 P001.0553"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00970 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1425145) 16777216, degreeTerms% "00970 1;00971 \
    -1;04832 -1;04893 -1;05633 -2;05793 -2;06762 -1;06962 -1;07270 -1;07380 -1;07816 -2;08016 -2;0\
    8128 -1;08218 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00971 P001.0523;04832 P001.0579;04893 R001.0533;05633 P001.0558;05793 P001.0547;05633 P001.056\
    4;05793 P001.0575;06762 P001.0559;06962 P001.0549;07270 P001.0568;07380 P001.0550;07816 P001.0\
    560;08016 P001.0551;07816 P001.0565;08016 P001.0552;08128 P001.0561;08218 P001.0553"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00970 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (204399) 33554432, degreeTerms% "00970 1;0097\
    6 -1;04037 -1;04192 -1;05633 -1;05793 -1;04608 -1;04679 -1;06762 -1;06962 -1;05568 -1;0576\
    7 -1;07816 -1;08016 -1;06736 -1;06936 -1;08128 -1;08218 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00976 P001.0576;04037 P001.0554;04192 P001.0539;04608 P001.0555;04679 P001.0541;05568 P001.055\
    6;05767 P001.0543;06736 P001.0557;06936 P001.0545;05633 P001.0558;05793 P001.0547;06762 P001.0\
    559;06962 P001.0549;07816 P001.0560;08016 P001.0551;08128 P001.0561;08218 P001.0553"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (204399) 33554432, degreeTerms% "00970 1;0097\
    6 -1;04037 -1;04192 -1;05633 -1;05793 -1;04608 -1;04679 -1;06762 -1;06962 -1;05568 -1;0576\
    7 -1;07816 -1;08016 -1;06736 -1;06936 -1;08128 -1;08218 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00970 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (963625) 67108864, degreeTerms% "00970 1;0097\
    3 -1;04777 -1;04881 -1;07270 -1;07380 -1;05568 -2;05767 -2;07816 -2;08016 -2;06736 -1;0693\
    6 -1;08128 -1;08218 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00973 P001.0523;04777 P001.0567;04881 P001.0578;05568 P001.0556;05767 P001.0543;05568 P001.056\
    3;05767 P001.0574;06736 P001.0557;06936 P001.0545;07270 P001.0568;07380 P001.0550;07816 P001.0\
    560;08016 P001.0551;07816 P001.0565;08016 P001.0552;08128 P001.0561;08218 P001.0553"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04828 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-242571) 16777216, degreeTerms% "04828 1;04833 -\
    1;16199 -1;16766 -1;16809 -2;18189 -2;21680 -1;22016 -1;16829 -1;21723 -1;18330 -2;22307 -2;22\
    423 -1;24395 -1;24143 -1;24208 -1;24533 -2;24840 -2;25113 -1;25358 -1;24588 -1;25221 -1;24969 \
    -2;25424 -2;25476 -1;25582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04833 R001.0465;16199 R001.0466;16766 R001.0467;16809 R001.0468;18189 R001.0469;16809 R001.047\
    0;18189 R001.0471;21680 R001.0472;22016 R001.0473;16829 R001.0474;21723 R001.0475;18330 R001.0\
    476;22307 R001.0477;18330 R001.0478;22307 R001.0479;22423 R001.0480;24395 R001.0481;24143 R001\
    .0482;24208 R001.0483;24533 R001.0484;24840 R001.0485;24533 R001.0486;24840 R001.0487;25113 R0\
    01.0488;25358 R001.0489;24588 R001.0490;25221 R001.0491;24969 R001.0492;25424 R001.0493;24969 \
    R001.0494;25424 R001.0495;25476 R001.0496;25582 R001.0497"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04828 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-65659) 16777216, degreeTerms% "04828 1;0483\
    2 -1;16413 -1;16766 -1;18044 -2;18189 -2;21946 -1;22016 -1;21698 -1;21723 -1;22207 -2;2230\
    7 -2;24347 -1;24395 -1;22100 -1;24208 -1;24785 -2;24840 -2;25329 -1;25358 -1;25175 -1;2522\
    1 -1;25388 -2;25424 -2;25524 -1;25582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04832 R001.0465;16413 R001.0498;16766 R001.0467;18044 R001.0499;18189 R001.0469;18044 R001.050\
    0;18189 R001.0471;21946 R001.0501;22016 R001.0473;21698 R001.0502;21723 R001.0475;22207 R001.0\
    503;22307 R001.0477;22207 R001.0504;22307 R001.0479;24347 R001.0505;24395 R001.0481;22100 R001\
    .0506;24208 R001.0483;24785 R001.0507;24840 R001.0485;24785 R001.0508;24840 R001.0487;25329 R0\
    01.0509;25358 R001.0489;25175 R001.0510;25221 R001.0491;25388 R001.0511;25424 R001.0493;25388 \
    R001.0512;25424 R001.0495;25524 R001.0513;25582 R001.0497"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04828 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-96681) 33554432, degreeTerms% "04828 1;0483\
    1 -1;16713 -1;16809 -1;18044 -1;18189 -1;21658 -1;21680 -1;21946 -1;22016 -1;18239 -1;1833\
    0 -1;22207 -1;22307 -1;22345 -1;22423 -1;24347 -1;24395 -1;24498 -1;24533 -1;24785 -1;2484\
    0 -1;25074 -1;25113 -1;25329 -1;25358 -1;24914 -1;24969 -1;25388 -1;25424 -1;25447 -1;2547\
    6 -1;25524 -1;25582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04831 R001.0514;16713 R001.0515;16809 R001.0468;18044 R001.0499;18189 R001.0469;21658 R001.051\
    6;21680 R001.0472;21946 R001.0501;22016 R001.0473;18239 R001.0517;18330 R001.0476;22207 R001.0\
    503;22307 R001.0477;22345 R001.0518;22423 R001.0480;24347 R001.0505;24395 R001.0481;24498 R001\
    .0519;24533 R001.0484;24785 R001.0507;24840 R001.0485;25074 R001.0520;25113 R001.0488;25329 R0\
    01.0509;25358 R001.0489;24914 R001.0521;24969 R001.0492;25388 R001.0511;25424 R001.0493;25447 \
    R001.0522;25476 R001.0496;25524 R001.0513;25582 R001.0497"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-96681) 33554432, degreeTerms% "04828 1;0483\
    1 -1;16713 -1;16809 -1;18044 -1;18189 -1;21658 -1;21680 -1;21946 -1;22016 -1;18239 -1;1833\
    0 -1;22207 -1;22307 -1;22345 -1;22423 -1;24347 -1;24395 -1;24498 -1;24533 -1;24785 -1;2484\
    0 -1;25074 -1;25113 -1;25329 -1;25358 -1;24914 -1;24969 -1;25388 -1;25424 -1;25447 -1;2547\
    6 -1;25524 -1;25582 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04828 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1400453) 33554432, degreeTerms% "04828 1;04830 \
    -1;16737 -1;16829 -1;21698 -1;21723 -1;18239 -2;18330 -2;22207 -2;22307 -2;22345 -1;22423 -1;2\
    4347 -1;24395 -1;24554 -1;24588 -1;25175 -1;25221 -1;24914 -2;24969 -2;25388 -2;25424 -2;2544\
    7 -1;25476 -1;25524 -1;25582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04830 R001.0465;16737 R001.0523;16829 R001.0474;21698 R001.0502;21723 R001.0475;18239 R001.051\
    7;18330 R001.0476;22207 R001.0503;22307 R001.0477;18239 R001.0524;18330 R001.0478;22207 R001.0\
    504;22307 R001.0479;22345 R001.0518;22423 R001.0480;24347 R001.0505;24395 R001.0481;24554 R001\
    .0532;24588 R001.0490;25175 R001.0510;25221 R001.0491;24914 R001.0521;24969 R001.0492;25388 R0\
    01.0511;25424 R001.0493;24914 R001.0526;24969 R001.0494;25388 R001.0512;25424 R001.0495;25447 \
    R001.0522;25476 R001.0496;25524 R001.0513;25582 R001.0497"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04828 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-505455) 67108864, degreeTerms% "04828 1;04829 \
    -1;21757 -1;24143 -1;22100 -1;24208 -1;24498 -2;24533 -2;24785 -2;24840 -2;25074 -1;25113 -1;2\
    5329 -1;25358 -1;24554 -1;24588 -1;25175 -1;25221 -1;24914 -2;24969 -2;25388 -2;25424 -2;2544\
    7 -1;25476 -1;25524 -1;25582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04829 R001.0465;21757 R001.0534;24143 R001.0482;22100 R001.0506;24208 R001.0483;24498 R001.051\
    9;24533 R001.0484;24785 R001.0507;24840 R001.0485;24498 R001.0528;24533 R001.0486;24785 R001.0\
    508;24840 R001.0487;25074 R001.0520;25113 R001.0488;25329 R001.0509;25358 R001.0489;24554 R001\
    .0532;24588 R001.0490;25175 R001.0510;25221 R001.0491;24914 R001.0521;24969 R001.0492;25388 R0\
    01.0511;25424 R001.0493;24914 R001.0526;24969 R001.0494;25388 R001.0512;25424 R001.0495;25447 \
    R001.0522;25476 R001.0496;25524 R001.0513;25582 R001.0497"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01908 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-935351) 16777216, degreeTerms% "01908 1;01911 \
    -1;04839 -1;06141 -1;07214 -2;08766 -2;11968 -1;12065 -1;07280 -1;12439 -1;10050 -2;12739 -2;1\
    3130 -1;13347 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01911 P002.0921;04839 P002.0938;06141 P002.0923;07214 P002.0939;08766 P002.0925;07214 P002.094\
    0;08766 P002.0927;11968 P002.0941;12065 R001.0537;07280 P002.0942;12439 P002.0931;10050 P002.0\
    943;12739 P002.0957;10050 P002.0944;12739 P002.0958;13130 P002.0959;13347 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01908 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2843575) 67108864, degreeTerms% "01908 1;0\
    1915 -1;04518 -1;06141 -1;06302 -2;08766 -2;09127 -1;12065 -1;12289 -1;12439 -1;12569 -2;1\
    2739 -2;12988 -1;13347 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01915 P002.0921;04518 P002.0922;06141 P002.0923;06302 P002.0924;08766 P002.0925;06302 P002.092\
    6;08766 P002.0927;09127 R001.0538;12065 R001.0537;12289 P002.0930;12439 P002.0931;12569 P002.0\
    953;12739 P002.0957;12569 P002.0954;12739 P002.0958;12988 P002.0936;13347 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01908 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (42339) 8388608, degreeTerms% "01908 1;01910 -1;\
    05196 -1;07214 -1;06302 -1;08766 -1;08573 -1;11968 -1;09127 -1;12065 -1;09605 -1;10050 -1;1256\
    9 -1;12739 -1;12821 -1;13130 -1;12988 -1;13347 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01910 P002.0946;05196 P002.0947;06302 P002.0924;07214 P002.0939;08766 P002.0925;08573 P002.094\
    8;09127 R001.0538;11968 P002.0941;12065 R001.0537;09605 P003.0960;12569 P002.0953;10050 P002.0\
    943;12739 P002.0957;12821 P003.0961;12988 P002.0936;13130 P002.0959;13347 P002.0937"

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
noncomputable def row14 : WeightedRow := ⟨mkRat (42339) 8388608, degreeTerms% "01908 1;01910 -1;\
    05196 -1;07214 -1;06302 -1;08766 -1;08573 -1;11968 -1;09127 -1;12065 -1;09605 -1;10050 -1;1256\
    9 -1;12739 -1;12821 -1;13130 -1;12988 -1;13347 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01908 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-438177) 33554432, degreeTerms% "01908 1;01909 \
    -1;05972 -1;07280 -1;12289 -1;12439 -1;09605 -2;10050 -2;12569 -2;12739 -2;12821 -1;13130 -1;1\
    2988 -1;13347 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01909 P002.0921;05972 P002.0951;12289 P002.0930;07280 P002.0942;12439 P002.0931;09605 P003.096\
    0;12569 P002.0953;10050 P002.0943;12739 P002.0957;09605 P003.0962;12569 P002.0954;10050 P002.0\
    944;12739 P002.0958;12821 P003.0961;12988 P002.0936;13130 P002.0959;13347 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04240
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04256


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04834 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-469269) 67108864, degreeTerms% "04834 1;04839 -\
    1;16200 -1;16770 -1;16814 -2;18194 -2;21681 -1;22021 -1;16830 -1;21731 -1;18342 -2;22325 -2;22\
    428 -1;24409 -1;24136 -1;24190 -1;24542 -2;24853 -2;25122 -1;25359 -1;24596 -1;25237 -1;24985 \
    -2;25426 -2;25477 -1;25583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04839 R001.0465;16200 R001.0466;16770 R001.0467;16814 R001.0468;18194 R001.0469;16814 R001.047\
    0;18194 R001.0471;21681 R001.0472;22021 R001.0473;16830 R001.0474;21731 R001.0475;18342 R001.0\
    476;22325 R001.0477;18342 R001.0478;22325 R001.0479;22428 R001.0480;24409 R001.0481;24136 R001\
    .0482;24190 R001.0483;24542 R001.0484;24853 R001.0485;24542 R001.0486;24853 R001.0487;25122 R0\
    01.0488;25359 R001.0489;24596 R001.0490;25237 R001.0491;24985 R001.0492;25426 R001.0539;24985 \
    R001.0494;25426 R001.0540;25477 R001.0496;25583 R001.0497"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04834 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1472529) 33554432, degreeTerms% "04834 1;04838 -\
    1;16403 -1;16770 -1;18049 -2;18194 -2;21951 -1;22021 -1;21704 -1;21731 -1;22225 -2;22325 -2;24\
    361 -1;24409 -1;22092 -1;24190 -1;24798 -2;24853 -2;25330 -1;25359 -1;25191 -1;25237 -1;25390 \
    -2;25426 -2;25525 -1;25583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04838 R001.0465;16403 R001.0498;16770 R001.0467;18049 R001.0499;18194 R001.0469;18049 R001.050\
    0;18194 R001.0471;21951 R001.0501;22021 R001.0473;21704 R001.0502;21731 R001.0475;22225 R001.0\
    503;22325 R001.0477;22225 R001.0504;22325 R001.0479;24361 R001.0505;24409 R001.0481;22092 R001\
    .0506;24190 R001.0483;24798 R001.0507;24853 R001.0485;24798 R001.0508;24853 R001.0487;25330 R0\
    01.0509;25359 R001.0489;25191 R001.0510;25237 R001.0491;25390 R001.0541;25426 R001.0539;25390 \
    R001.0542;25426 R001.0540;25525 R001.0513;25583 R001.0497"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04834 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (47745) 33554432, degreeTerms% "04834 1;0483\
    7 -1;16721 -1;16814 -1;18049 -1;18194 -1;21660 -1;21681 -1;21951 -1;22021 -1;18251 -1;1834\
    2 -1;22225 -1;22325 -1;22350 -1;22428 -1;24361 -1;24409 -1;24515 -1;24542 -1;24798 -1;2485\
    3 -1;25083 -1;25122 -1;25330 -1;25359 -1;24930 -1;24985 -1;25390 -1;25426 -1;25448 -1;2547\
    7 -1;25525 -1;25583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04837 R001.0514;16721 R001.0515;16814 R001.0468;18049 R001.0499;18194 R001.0469;21660 R001.051\
    6;21681 R001.0472;21951 R001.0501;22021 R001.0473;18251 R001.0517;18342 R001.0476;22225 R001.0\
    503;22325 R001.0477;22350 R001.0518;22428 R001.0480;24361 R001.0505;24409 R001.0481;24515 R001\
    .0519;24542 R001.0484;24798 R001.0507;24853 R001.0485;25083 R001.0520;25122 R001.0488;25330 R0\
    01.0509;25359 R001.0489;24930 R001.0521;24985 R001.0492;25390 R001.0541;25426 R001.0539;25448 \
    R001.0522;25477 R001.0496;25525 R001.0513;25583 R001.0497"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (47745) 33554432, degreeTerms% "04834 1;0483\
    7 -1;16721 -1;16814 -1;18049 -1;18194 -1;21660 -1;21681 -1;21951 -1;22021 -1;18251 -1;1834\
    2 -1;22225 -1;22325 -1;22350 -1;22428 -1;24361 -1;24409 -1;24515 -1;24542 -1;24798 -1;2485\
    3 -1;25083 -1;25122 -1;25330 -1;25359 -1;24930 -1;24985 -1;25390 -1;25426 -1;25448 -1;2547\
    7 -1;25525 -1;25583 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04834 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-221953) 16777216, degreeTerms% "04834 1;04836 -\
    1;16738 -1;16830 -1;21704 -1;21731 -1;18251 -2;18342 -2;22225 -2;22325 -2;22350 -1;22428 -1;24\
    361 -1;24409 -1;24558 -1;24596 -1;25191 -1;25237 -1;24930 -2;24985 -2;25390 -2;25426 -2;25448 \
    -1;25477 -1;25525 -1;25583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04836 R001.0465;16738 R001.0523;16830 R001.0474;21704 R001.0502;21731 R001.0475;18251 R001.051\
    7;18342 R001.0476;22225 R001.0503;22325 R001.0477;18251 R001.0524;18342 R001.0478;22225 R001.0\
    504;22325 R001.0479;22350 R001.0518;22428 R001.0480;24361 R001.0505;24409 R001.0481;24558 R001\
    .0532;24596 R001.0490;25191 R001.0510;25237 R001.0491;24930 R001.0521;24985 R001.0492;25390 R0\
    01.0541;25426 R001.0539;24930 R001.0526;24985 R001.0494;25390 R001.0542;25426 R001.0540;25448 \
    R001.0522;25477 R001.0496;25525 R001.0513;25583 R001.0497"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04834 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-784611) 8388608, degreeTerms% "04834 1;0483\
    5 -1;21758 -1;24136 -1;22092 -1;24190 -1;24515 -2;24542 -2;24798 -2;24853 -2;25083 -1;2512\
    2 -1;25330 -1;25359 -1;24558 -1;24596 -1;25191 -1;25237 -1;24930 -2;24985 -2;25390 -2;2542\
    6 -2;25448 -1;25477 -1;25525 -1;25583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04835 R001.0465;21758 R001.0527;24136 R001.0482;22092 R001.0506;24190 R001.0483;24515 R001.051\
    9;24542 R001.0484;24798 R001.0507;24853 R001.0485;24515 R001.0528;24542 R001.0486;24798 R001.0\
    508;24853 R001.0487;25083 R001.0520;25122 R001.0488;25330 R001.0509;25359 R001.0489;24558 R001\
    .0532;24596 R001.0490;25191 R001.0510;25237 R001.0491;24930 R001.0521;24985 R001.0492;25390 R0\
    01.0541;25426 R001.0539;24930 R001.0526;24985 R001.0494;25390 R001.0542;25426 R001.0540;25448 \
    R001.0522;25477 R001.0496;25525 R001.0513;25583 R001.0497"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01945 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3659843) 67108864, degreeTerms% "01945 1;01948 \
    -1;04845 -1;06160 -1;07208 -2;08801 -2;11980 -1;12082 -1;07291 -1;12422 -1;10029 -2;12745 -2;1\
    3134 -1;13360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01948 P002.0921;04845 P002.0938;06160 P002.0923;07208 P002.0939;08801 P002.0925;07208 P002.094\
    0;08801 P002.0927;11980 P002.0941;12082 R001.0537;07291 P002.0942;12422 P002.0931;10029 P002.0\
    943;12745 P002.0957;10029 P002.0944;12745 P002.0958;13134 P002.0959;13360 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01945 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-371465) 67108864, degreeTerms% "01945 1;01952 -\
    1;04536 -1;06160 -1;06316 -2;08801 -2;09132 -1;12082 -1;12316 -1;12422 -1;12580 -2;12745 -2;13\
    001 -1;13360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01952 P002.0921;04536 P002.0922;06160 P002.0923;06316 P002.0924;08801 P002.0925;06316 P002.092\
    6;08801 P002.0927;09132 R001.0538;12082 R001.0537;12316 P002.0930;12422 P002.0931;12580 P002.0\
    953;12745 P002.0957;12580 P002.0954;12745 P002.0958;13001 P002.0936;13360 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01945 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-235997) 67108864, degreeTerms% "01945 1;01947 -\
    1;05133 -1;07208 -1;06316 -1;08801 -1;08579 -1;11980 -1;09132 -1;12082 -1;09591 -1;10029 -1;12\
    580 -1;12745 -1;12825 -1;13134 -1;13001 -1;13360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01947 P002.0946;05133 P002.0947;06316 P002.0924;07208 P002.0939;08801 P002.0925;08579 P002.094\
    8;09132 R001.0538;11980 P002.0941;12082 R001.0537;09591 P003.0960;12580 P002.0953;10029 P002.0\
    943;12745 P002.0957;12825 P003.0961;13001 P002.0936;13134 P002.0959;13360 P002.0937"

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
noncomputable def row9 : WeightedRow := ⟨mkRat (-235997) 67108864, degreeTerms% "01945 1;01947 -\
    1;05133 -1;07208 -1;06316 -1;08801 -1;08579 -1;11980 -1;09132 -1;12082 -1;09591 -1;10029 -1;12\
    580 -1;12745 -1;12825 -1;13134 -1;13001 -1;13360 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01945 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-874885) 33554432, degreeTerms% "01945 1;01946 \
    -1;05997 -1;07291 -1;12316 -1;12422 -1;09591 -2;10029 -2;12580 -2;12745 -2;12825 -1;13134 -1;1\
    3001 -1;13360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01946 P002.0921;05997 P002.0951;12316 P002.0930;07291 P002.0942;12422 P002.0931;09591 P003.096\
    0;12580 P002.0953;10029 P002.0943;12745 P002.0957;09591 P003.0962;12580 P002.0954;10029 P002.0\
    944;12745 P002.0958;12825 P003.0961;13001 P002.0936;13134 P002.0959;13360 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04840 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-36903) 8388608, degreeTerms% "04840 1;0484\
    5 -1;16201 -1;16771 -1;16813 -2;18196 -2;21682 -1;22023 -1;16832 -1;21728 -1;18339 -2;2231\
    9 -2;22430 -1;24410 -1;24138 -1;24195 -1;24541 -2;24854 -2;25123 -1;25360 -1;24597 -1;2523\
    6 -1;24984 -2;25427 -2;25478 -1;25584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04845 R001.0465;16201 R001.0466;16771 R001.0467;16813 R001.0468;18196 R001.0469;16813 R001.047\
    0;18196 R001.0471;21682 R001.0472;22023 R001.0473;16832 R001.0474;21728 R001.0475;18339 R001.0\
    476;22319 R001.0477;18339 R001.0478;22319 R001.0479;22430 R001.0480;24410 R001.0481;24138 R001\
    .0529;24195 R001.0483;24541 R001.0484;24854 R001.0485;24541 R001.0486;24854 R001.0487;25123 R0\
    01.0488;25360 R001.0489;24597 R001.0490;25236 R001.0491;24984 R001.0492;25427 R001.0493;24984 \
    R001.0494;25427 R001.0495;25478 R001.0496;25584 R001.0497"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04840 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-87661) 67108864, degreeTerms% "04840 1;04844 -\
    1;16407 -1;16771 -1;18051 -2;18196 -2;21953 -1;22023 -1;21702 -1;21728 -1;22219 -2;22319 -2;24\
    362 -1;24410 -1;22096 -1;24195 -1;24799 -2;24854 -2;25331 -1;25360 -1;25190 -1;25236 -1;25391 \
    -2;25427 -2;25526 -1;25584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04844 R001.0465;16407 R001.0498;16771 R001.0467;18051 R001.0499;18196 R001.0469;18051 R001.050\
    0;18196 R001.0471;21953 R001.0501;22023 R001.0473;21702 R001.0502;21728 R001.0475;22219 R001.0\
    503;22319 R001.0477;22219 R001.0504;22319 R001.0479;24362 R001.0505;24410 R001.0481;22096 R001\
    .0506;24195 R001.0483;24799 R001.0507;24854 R001.0485;24799 R001.0508;24854 R001.0487;25331 R0\
    01.0509;25360 R001.0489;25190 R001.0510;25236 R001.0491;25391 R001.0511;25427 R001.0493;25391 \
    R001.0512;25427 R001.0495;25526 R001.0513;25584 R001.0497"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04840 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-276939) 33554432, degreeTerms% "04840 1;04\
    843 -1;16718 -1;16813 -1;18051 -1;18196 -1;21661 -1;21682 -1;21953 -1;22023 -1;18248 -1;18\
    339 -1;22219 -1;22319 -1;22352 -1;22430 -1;24362 -1;24410 -1;24512 -1;24541 -1;24799 -1;24\
    854 -1;25084 -1;25123 -1;25331 -1;25360 -1;24929 -1;24984 -1;25391 -1;25427 -1;25449 -1;25\
    478 -1;25526 -1;25584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04843 R001.0514;16718 R001.0515;16813 R001.0468;18051 R001.0499;18196 R001.0469;21661 R001.051\
    6;21682 R001.0472;21953 R001.0501;22023 R001.0473;18248 R001.0517;18339 R001.0476;22219 R001.0\
    503;22319 R001.0477;22352 R001.0518;22430 R001.0480;24362 R001.0505;24410 R001.0481;24512 R001\
    .0519;24541 R001.0484;24799 R001.0507;24854 R001.0485;25084 R001.0520;25123 R001.0488;25331 R0\
    01.0509;25360 R001.0489;24929 R001.0521;24984 R001.0492;25391 R001.0511;25427 R001.0493;25449 \
    R001.0522;25478 R001.0496;25526 R001.0513;25584 R001.0497"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-276939) 33554432, degreeTerms% "04840 1;04\
    843 -1;16718 -1;16813 -1;18051 -1;18196 -1;21661 -1;21682 -1;21953 -1;22023 -1;18248 -1;18\
    339 -1;22219 -1;22319 -1;22352 -1;22430 -1;24362 -1;24410 -1;24512 -1;24541 -1;24799 -1;24\
    854 -1;25084 -1;25123 -1;25331 -1;25360 -1;24929 -1;24984 -1;25391 -1;25427 -1;25449 -1;25\
    478 -1;25526 -1;25584 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04840 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-356993) 67108864, degreeTerms% "04840 1;04842 \
    -1;16740 -1;16832 -1;21702 -1;21728 -1;18248 -2;18339 -2;22219 -2;22319 -2;22352 -1;22430 -1;2\
    4362 -1;24410 -1;24560 -1;24597 -1;25190 -1;25236 -1;24929 -2;24984 -2;25391 -2;25427 -2;2544\
    9 -1;25478 -1;25526 -1;25584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04842 R001.0465;16740 R001.0523;16832 R001.0474;21702 R001.0502;21728 R001.0475;18248 R001.051\
    7;18339 R001.0476;22219 R001.0503;22319 R001.0477;18248 R001.0524;18339 R001.0478;22219 R001.0\
    504;22319 R001.0479;22352 R001.0518;22430 R001.0480;24362 R001.0505;24410 R001.0481;24560 R001\
    .0532;24597 R001.0490;25190 R001.0510;25236 R001.0491;24929 R001.0521;24984 R001.0492;25391 R0\
    01.0511;25427 R001.0493;24929 R001.0526;24984 R001.0494;25391 R001.0512;25427 R001.0495;25449 \
    R001.0522;25478 R001.0496;25526 R001.0513;25584 R001.0497"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04272


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04840 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4103609) 67108864, degreeTerms% "04840 1;04841 \
    -1;21761 -1;24138 -1;22096 -1;24195 -1;24512 -2;24541 -2;24799 -2;24854 -2;25084 -1;25123 -1;2\
    5331 -1;25360 -1;24560 -1;24597 -1;25190 -1;25236 -1;24929 -2;24984 -2;25391 -2;25427 -2;2544\
    9 -1;25478 -1;25526 -1;25584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04841 R001.0465;21761 R001.0527;24138 R001.0529;22096 R001.0506;24195 R001.0483;24512 R001.051\
    9;24541 R001.0484;24799 R001.0507;24854 R001.0485;24512 R001.0528;24541 R001.0486;24799 R001.0\
    508;24854 R001.0487;25084 R001.0520;25123 R001.0488;25331 R001.0509;25360 R001.0489;24560 R001\
    .0532;24597 R001.0490;25190 R001.0510;25236 R001.0491;24929 R001.0521;24984 R001.0492;25391 R0\
    01.0511;25427 R001.0493;24929 R001.0526;24984 R001.0494;25391 R001.0512;25427 R001.0495;25449 \
    R001.0522;25478 R001.0496;25526 R001.0513;25584 R001.0497"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00071 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1834305) 33554432, degreeTerms% "00071 1;00072 \
    -1;00466 -1;00591 -2;00679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00072 P001.0443;00466 P001.0483;00591 P001.0482;00591 P001.0479;00679 P001.0602"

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
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00071 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-408923) 33554432, degreeTerms% "00071 1;00076 -\
    1;00276 -1;00591 -1;00526 -1;00679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00076 P001.0603;00276 P001.0481;00526 P001.0604;00591 P001.0482;00679 P001.0602"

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
noncomputable def row3 : WeightedRow := ⟨mkRat (-408923) 33554432, degreeTerms% "00071 1;00076 -\
    1;00276 -1;00591 -1;00526 -1;00679 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00460 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-170207) 67108864, degreeTerms% "00460 1;00467 -\
    1;00994 -1;02503 -1;01673 -2;03072 -2;02400 -1;03516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00467 P001.0481;00994 P001.0566;01673 P001.0524;01673 P001.0525;02400 P001.0526;02503 P003.096\
    5;03072 P001.0528;03072 P001.0570;03516 P001.0605"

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
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00460 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1521391) 33554432, degreeTerms% "00460 1;00461 \
    -1;02026 -1;02503 -1;02730 -2;03072 -2;03270 -1;03516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00461 P001.0481;02026 P001.0537;02503 P003.0965;02730 P001.0533;03072 P001.0528;02730 P001.058\
    1;03072 P001.0570;03270 P001.0606;03516 P001.0605"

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
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00460 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (147615) 33554432, degreeTerms% "00460 1;0046\
    3 -1;01174 -1;01673 -1;02730 -1;03072 -1;02214 -1;02400 -1;03270 -1;03516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00463 P001.0571;01174 P001.0531;01673 P001.0524;02214 P001.0532;02400 P001.0526;02730 P001.053\
    3;03072 P001.0528;03270 P001.0606;03516 P001.0605"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (147615) 33554432, degreeTerms% "00460 1;0046\
    3 -1;01174 -1;01673 -1;02730 -1;03072 -1;02214 -1;02400 -1;03270 -1;03516 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02019 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-65117) 16777216, degreeTerms% "02019 1;0202\
    2 -1;04851 -1;06205 -1;07195 -2;08906 -2;12011 -1;12135 -1;07296 -1;12411 -1;10015 -2;1274\
    1 -2;13138 -1;13386 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02022 P002.0921;04851 P002.0938;06205 P002.0923;07195 P002.0939;08906 P002.0925;07195 P002.094\
    0;08906 P002.0927;12011 P002.0941;12135 R001.0537;07296 P002.0942;12411 P002.0931;10015 P002.0\
    943;12741 P002.0933;10015 P002.0944;12741 P002.0935;13138 P002.0959;13386 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02019 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-802221) 67108864, degreeTerms% "02019 1;02026 -\
    1;04558 -1;06205 -1;06365 -2;08906 -2;09144 -1;12135 -1;12331 -1;12411 -1;12571 -2;12741 -2;13\
    027 -1;13386 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02026 P002.0921;04558 P002.0922;06205 P002.0923;06365 P002.0924;08906 P002.0925;06365 P002.092\
    6;08906 P002.0927;09144 R001.0538;12135 R001.0537;12331 P002.0955;12411 P002.0931;12571 P003.0\
    963;12741 P002.0933;12571 P003.0964;12741 P002.0935;13027 P002.0936;13386 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02019 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-625171) 67108864, degreeTerms% "02019 1;02021 \
    -1;05112 -1;07195 -1;06365 -1;08906 -1;08599 -1;12011 -1;09144 -1;12135 -1;09579 -1;10015 -1;1\
    2571 -1;12741 -1;12829 -1;13138 -1;13027 -1;13386 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02021 P002.0946;05112 P002.0947;06365 P002.0924;07195 P002.0939;08906 P002.0925;08599 P002.094\
    8;09144 R001.0538;12011 P002.0941;12135 R001.0537;09579 P003.0960;12571 P003.0963;10015 P002.0\
    943;12741 P002.0933;12829 P003.0961;13027 P002.0936;13138 P002.0959;13386 P002.0937"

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
noncomputable def row11 : WeightedRow := ⟨mkRat (-625171) 67108864, degreeTerms% "02019 1;02021 \
    -1;05112 -1;07195 -1;06365 -1;08906 -1;08599 -1;12011 -1;09144 -1;12135 -1;09579 -1;10015 -1;1\
    2571 -1;12741 -1;12829 -1;13138 -1;13027 -1;13386 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02019 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-463555) 33554432, degreeTerms% "02019 1;02020 \
    -1;06067 -1;07296 -1;12331 -1;12411 -1;09579 -2;10015 -2;12571 -2;12741 -2;12829 -1;13138 -1;1\
    3027 -1;13386 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02020 P002.0921;06067 P002.0951;12331 P002.0955;07296 P002.0942;12411 P002.0931;09579 P003.096\
    0;12571 P003.0963;10015 P002.0943;12741 P002.0933;09579 P003.0962;12571 P003.0964;10015 P002.0\
    944;12741 P002.0935;12829 P003.0961;13027 P002.0936;13138 P002.0959;13386 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00459 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-439271) 16777216, degreeTerms% "00459 1;00466 \
    -1;00993 -1;01672 -2;02399 -1;02501 -1;03070 -2;03515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00466 P001.0481;00993 P001.0523;01672 P001.0524;01672 P001.0525;02399 P001.0526;02501 P001.052\
    7;03070 P001.0528;03070 P001.0570;03515 P001.0605"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00459 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (512163) 67108864, degreeTerms% "00459 1;00462 -\
    1;01172 -1;01672 -1;02213 -1;02399 -1;02727 -1;03070 -1;03269 -1;03515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00462 P001.0571;01172 P001.0531;01672 P001.0524;02213 P001.0532;02399 P001.0526;02727 P001.053\
    3;03070 P001.0528;03269 P001.0606;03515 P001.0605"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (512163) 67108864, degreeTerms% "00459 1;00462 -\
    1;01172 -1;01672 -1;02213 -1;02399 -1;02727 -1;03070 -1;03269 -1;03515 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04272
end
end

/- ENReplay.Batches.Degree.B0067 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04288


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00459 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2347335) 33554432, degreeTerms% "00459 1;00460 \
    -1;02019 -1;02501 -1;02727 -2;03070 -2;03269 -1;03515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00460 P001.0481;02019 P001.0537;02501 P001.0527;02727 P001.0533;03070 P001.0528;02727 P001.058\
    1;03070 P001.0570;03269 P001.0606;03515 P001.0605"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00986 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-84825) 16777216, degreeTerms% "00986 1;0099\
    4 -1;03870 -1;04898 -1;04199 -2;05812 -2;04685 -1;07007 -1;04896 -1;07403 -1;05810 -2;0806\
    2 -2;07006 -1;08224 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00994 P001.0523;03870 P004.1448;04199 P001.0539;04199 P001.0540;04685 P001.0541;04896 P001.054\
    2;05810 P001.0543;05810 P001.0574;07006 P001.0545;04898 R001.0533;05812 P001.0547;05812 P001.0\
    575;07007 P001.0549;07403 P001.0550;08062 P001.0551;08062 P001.0552;08224 P001.0553"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00986 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-392625) 67108864, degreeTerms% "00986 1;00987 -\
    1;04850 -1;04898 -1;05668 -2;05812 -2;06807 -1;07007 -1;07293 -1;07403 -1;07862 -2;08062 -2;08\
    134 -1;08224 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00987 P001.0523;04850 P001.0579;04898 R001.0533;05668 P001.0558;05812 P001.0547;05668 P001.056\
    4;05812 P001.0575;06807 P001.0559;07007 P001.0549;07293 P001.0568;07403 P001.0550;07862 P001.0\
    560;08062 P001.0551;07862 P001.0565;08062 P001.0552;08134 P001.0561;08224 P001.0553"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00986 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (494259) 67108864, degreeTerms% "00986 1;0099\
    0 -1;04051 -1;04199 -1;05668 -1;05812 -1;04621 -1;04685 -1;06807 -1;07007 -1;05666 -1;0581\
    0 -1;07862 -1;08062 -1;06806 -1;07006 -1;08134 -1;08224 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00990 P001.0576;04051 P001.0554;04199 P001.0539;04621 P001.0555;04685 P001.0541;05666 P001.055\
    6;05810 P001.0543;06806 P001.0557;07006 P001.0545;05668 P001.0558;05812 P001.0547;06807 P001.0\
    559;07007 P001.0549;07862 P001.0560;08062 P001.0551;08134 P001.0561;08224 P001.0553"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (494259) 67108864, degreeTerms% "00986 1;0099\
    0 -1;04051 -1;04199 -1;05668 -1;05812 -1;04621 -1;04685 -1;06807 -1;07007 -1;05666 -1;0581\
    0 -1;07862 -1;08062 -1;06806 -1;07006 -1;08134 -1;08224 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00986 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-831159) 16777216, degreeTerms% "00986 1;00988 -\
    1;04847 -1;04896 -1;07293 -1;07403 -1;05666 -2;05810 -2;07862 -2;08062 -2;06806 -1;07006 -1;08\
    134 -1;08224 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00988 P001.0523;04847 P001.0567;04896 P001.0542;05666 P001.0556;05810 P001.0543;05666 P001.056\
    3;05810 P001.0574;06806 P001.0557;07006 P001.0545;07293 P001.0568;07403 P001.0550;07862 P001.0\
    560;08062 P001.0551;07862 P001.0565;08062 P001.0552;08134 P001.0561;08224 P001.0553"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04846 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-503355) 67108864, degreeTerms% "04846 1;04851 -\
    1;16202 -1;16772 -1;16811 -2;18199 -2;21683 -1;22027 -1;16833 -1;21726 -1;18337 -2;22316 -2;22\
    434 -1;24411 -1;24144 -1;24211 -1;24539 -2;24855 -2;25124 -1;25361 -1;24598 -1;25235 -1;24983 \
    -2;25426 -2;25479 -1;25585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04851 R001.0465;16202 R001.0466;16772 R001.0467;16811 R001.0468;18199 R001.0469;16811 R001.047\
    0;18199 R001.0471;21683 R001.0472;22027 R001.0473;16833 R001.0474;21726 R001.0475;18337 R001.0\
    476;22316 R001.0477;18337 R001.0478;22316 R001.0479;22434 R001.0480;24411 R001.0481;24144 R001\
    .0529;24211 R001.0483;24539 R001.0484;24855 R001.0485;24539 R001.0486;24855 R001.0487;25124 R0\
    01.0488;25361 R001.0489;24598 R001.0490;25235 R001.0491;24983 R001.0492;25426 R001.0493;24983 \
    R001.0494;25426 R001.0495;25479 R001.0496;25585 R001.0497"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04846 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (17817) 67108864, degreeTerms% "04846 1;0485\
    0 -1;16414 -1;16772 -1;18054 -2;18199 -2;21957 -1;22027 -1;21701 -1;21726 -1;22216 -2;2231\
    6 -2;24363 -1;24411 -1;22107 -1;24211 -1;24800 -2;24855 -2;25332 -1;25361 -1;25189 -1;2523\
    5 -1;25390 -2;25426 -2;25527 -1;25585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04850 R001.0465;16414 R001.0498;16772 R001.0467;18054 R001.0499;18199 R001.0469;18054 R001.050\
    0;18199 R001.0471;21957 R001.0501;22027 R001.0473;21701 R001.0502;21726 R001.0475;22216 R001.0\
    503;22316 R001.0477;22216 R001.0504;22316 R001.0479;24363 R001.0505;24411 R001.0481;22107 R001\
    .0506;24211 R001.0483;24800 R001.0507;24855 R001.0485;24800 R001.0508;24855 R001.0487;25332 R0\
    01.0509;25361 R001.0489;25189 R001.0510;25235 R001.0491;25390 R001.0511;25426 R001.0493;25390 \
    R001.0512;25426 R001.0495;25527 R001.0513;25585 R001.0497"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04846 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (579957) 67108864, degreeTerms% "04846 1;0484\
    9 -1;16716 -1;16811 -1;18054 -1;18199 -1;21663 -1;21683 -1;21957 -1;22027 -1;18246 -1;1833\
    7 -1;22216 -1;22316 -1;22356 -1;22434 -1;24363 -1;24411 -1;24510 -1;24539 -1;24800 -1;2485\
    5 -1;25085 -1;25124 -1;25332 -1;25361 -1;24928 -1;24983 -1;25390 -1;25426 -1;25450 -1;2547\
    9 -1;25527 -1;25585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04849 R001.0514;16716 R001.0515;16811 R001.0468;18054 R001.0499;18199 R001.0469;21663 R001.051\
    6;21683 R001.0472;21957 R001.0501;22027 R001.0473;18246 R001.0517;18337 R001.0476;22216 R001.0\
    503;22316 R001.0477;22356 R001.0518;22434 R001.0480;24363 R001.0505;24411 R001.0481;24510 R001\
    .0519;24539 R001.0484;24800 R001.0507;24855 R001.0485;25085 R001.0520;25124 R001.0488;25332 R0\
    01.0509;25361 R001.0489;24928 R001.0521;24983 R001.0492;25390 R001.0511;25426 R001.0493;25450 \
    R001.0522;25479 R001.0496;25527 R001.0513;25585 R001.0497"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (579957) 67108864, degreeTerms% "04846 1;0484\
    9 -1;16716 -1;16811 -1;18054 -1;18199 -1;21663 -1;21683 -1;21957 -1;22027 -1;18246 -1;1833\
    7 -1;22216 -1;22316 -1;22356 -1;22434 -1;24363 -1;24411 -1;24510 -1;24539 -1;24800 -1;2485\
    5 -1;25085 -1;25124 -1;25332 -1;25361 -1;24928 -1;24983 -1;25390 -1;25426 -1;25450 -1;2547\
    9 -1;25527 -1;25585 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04846 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2379) 33554432, degreeTerms% "04846 1;0484\
    8 -1;16743 -1;16833 -1;21701 -1;21726 -1;18246 -2;18337 -2;22216 -2;22316 -2;22356 -1;2243\
    4 -1;24363 -1;24411 -1;24561 -1;24598 -1;25189 -1;25235 -1;24928 -2;24983 -2;25390 -2;2542\
    6 -2;25450 -1;25479 -1;25527 -1;25585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04848 R001.0465;16743 R001.0523;16833 R001.0474;21701 R001.0502;21726 R001.0475;18246 R001.051\
    7;18337 R001.0476;22216 R001.0503;22316 R001.0477;18246 R001.0524;18337 R001.0478;22216 R001.0\
    504;22316 R001.0479;22356 R001.0518;22434 R001.0480;24363 R001.0505;24411 R001.0481;24561 R001\
    .0532;24598 R001.0490;25189 R001.0510;25235 R001.0491;24928 R001.0521;24983 R001.0492;25390 R0\
    01.0511;25426 R001.0493;24928 R001.0526;24983 R001.0494;25390 R001.0512;25426 R001.0495;25450 \
    R001.0522;25479 R001.0496;25527 R001.0513;25585 R001.0497"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04846 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-129191) 8388608, degreeTerms% "04846 1;04847 -\
    1;21765 -1;24144 -1;22107 -1;24211 -1;24510 -2;24539 -2;24800 -2;24855 -2;25085 -1;25124 -1;25\
    332 -1;25361 -1;24561 -1;24598 -1;25189 -1;25235 -1;24928 -2;24983 -2;25390 -2;25426 -2;25450 \
    -1;25479 -1;25527 -1;25585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04847 R001.0465;21765 R001.0527;24144 R001.0529;22107 R001.0506;24211 R001.0483;24510 R001.051\
    9;24539 R001.0484;24800 R001.0507;24855 R001.0485;24510 R001.0528;24539 R001.0486;24800 R001.0\
    508;24855 R001.0487;25085 R001.0520;25124 R001.0488;25332 R001.0509;25361 R001.0489;24561 R001\
    .0532;24598 R001.0490;25189 R001.0510;25235 R001.0491;24928 R001.0521;24983 R001.0492;25390 R0\
    01.0511;25426 R001.0493;24928 R001.0526;24983 R001.0494;25390 R001.0512;25426 R001.0495;25450 \
    R001.0522;25479 R001.0496;25527 R001.0513;25585 R001.0497"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02431 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-577283) 33554432, degreeTerms% "02431 1;02435 \
    -1;04857 -1;07301 -1;07330 -2;10057 -2;12449 -1;13144 -1;07361 -1;12475 -1;10144 -2;13239 -2;1\
    3293 -1;14557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02435 P003.1073;04857 P003.1074;07301 P003.1075;07330 P003.1076;10057 P003.1077;07330 P003.107\
    8;10057 P003.1079;12449 P003.1080;13144 P003.1081;07361 P003.1082;12475 P003.1083;10144 P003.1\
    084;13239 P003.1085;10144 P003.1086;13239 P003.1087;13293 P003.1088;14557 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02431 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-7047) 524288, degreeTerms% "02431 1;02434 -1;0\
    6073 -1;07301 -1;09618 -2;10057 -2;12835 -1;13144 -1;12377 -1;12475 -1;12880 -2;13239 -2;1449\
    6 -1;14557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02434 P003.1073;06073 P003.1090;07301 P003.1075;09618 P003.1091;10057 P003.1077;09618 P003.109\
    2;10057 P003.1079;12835 P003.1093;13144 P003.1081;12377 P003.1094;12475 P003.1083;12880 P003.1\
    095;13239 P003.1085;12880 P003.1096;13239 P003.1087;14496 P003.1097;14557 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02431 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (245) 131072, degreeTerms% "02431 1;02433 -1;061\
    67 -1;07330 -1;09618 -1;10057 -1;12340 -1;12449 -1;12835 -1;13144 -1;09672 -1;10144 -1;12880 -\
    1;13239 -1;12934 -1;13293 -1;14496 -1;14557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02433 P003.1098;06167 P003.1099;07330 P003.1076;09618 P003.1091;10057 P003.1077;12340 P003.110\
    0;12449 P003.1080;12835 P003.1093;13144 P003.1081;09672 P003.1101;10144 P003.1084;12880 P003.1\
    095;13239 P003.1085;12934 P003.1102;13293 P003.1088;14496 P003.1097;14557 P003.1089"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (245) 131072, degreeTerms% "02431 1;02433 -1;061\
    67 -1;07330 -1;09618 -1;10057 -1;12340 -1;12449 -1;12835 -1;13144 -1;09672 -1;10144 -1;12880 -\
    1;13239 -1;12934 -1;13293 -1;14496 -1;14557 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04304


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02431 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-257975) 33554432, degreeTerms% "02431 1;02432 -\
    1;06193 -1;07361 -1;12377 -1;12475 -1;09672 -2;10144 -2;12880 -2;13239 -2;12934 -1;13293 -1;14\
    496 -1;14557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02432 P003.1073;06193 P003.1103;07361 P003.1082;12377 P003.1094;12475 P003.1083;09672 P003.110\
    1;10144 P003.1084;12880 P003.1095;13239 P003.1085;09672 P003.1104;10144 P003.1086;12880 P003.1\
    096;13239 P003.1087;12934 P003.1102;13293 P003.1088;14496 P003.1097;14557 P003.1089"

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
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04852 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1537433) 33554432, degreeTerms% "04852 1;04857 \
    -1;16203 -1;16834 -1;16840 -2;18343 -2;21733 -1;22435 -1;16846 -1;21739 -1;18358 -2;22452 -2;2\
    2461 -1;24436 -1;24455 -1;24599 -1;24608 -2;25024 -2;25278 -1;25538 -1;24614 -1;25286 -1;2503\
    4 -2;25547 -2;25557 -1;25605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04857 P003.1074;16203 R001.0543;16834 R001.0544;16840 R001.0545;18343 R001.0546;16840 R001.054\
    7;18343 R001.0548;21733 R001.0549;22435 R001.0550;16846 R001.0551;21739 R001.0552;18358 R001.0\
    553;22452 R001.0554;18358 R001.0555;22452 R001.0556;22461 R001.0557;24436 R001.0558;24455 R001\
    .0559;24599 R001.0560;24608 R001.0561;25024 R001.0562;24608 R001.0563;25024 R001.0564;25278 R0\
    01.0565;25538 R001.0566;24614 R001.0567;25286 R001.0568;25034 R001.0569;25547 R001.0570;25034 \
    R001.0571;25547 R001.0572;25557 R001.0573;25605 R001.0574"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04852 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (371661) 67108864, degreeTerms% "04852 1;0485\
    6 -1;16744 -1;16834 -1;18252 -2;18343 -2;22357 -1;22435 -1;21715 -1;21739 -1;22365 -2;2245\
    2 -2;24412 -1;24436 -1;24562 -1;24599 -1;24986 -2;25024 -2;25480 -1;25538 -1;25246 -1;2528\
    6 -1;25489 -2;25547 -2;25586 -1;25605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04856 P003.1074;16744 R001.0575;16834 R001.0544;18252 R001.0576;18343 R001.0546;18252 R001.057\
    7;18343 R001.0548;22357 R001.0578;22435 R001.0550;21715 R001.0579;21739 R001.0552;22365 R001.0\
    580;22452 R001.0554;22365 R001.0581;22452 R001.0556;24412 R001.0582;24436 R001.0558;24562 R001\
    .0583;24599 R001.0560;24986 R001.0584;25024 R001.0562;24986 R001.0585;25024 R001.0564;25480 R0\
    01.0586;25538 R001.0566;25246 R001.0587;25286 R001.0568;25489 R001.0588;25547 R001.0570;25489 \
    R001.0589;25547 R001.0572;25586 R001.0590;25605 R001.0574"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04852 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (874821) 67108864, degreeTerms% "04852 1;0485\
    5 -1;16751 -1;16840 -1;18252 -1;18343 -1;21708 -1;21733 -1;22357 -1;22435 -1;18261 -1;1835\
    8 -1;22365 -1;22452 -1;22374 -1;22461 -1;24412 -1;24436 -1;24570 -1;24608 -1;24986 -1;2502\
    4 -1;25238 -1;25278 -1;25480 -1;25538 -1;24996 -1;25034 -1;25489 -1;25547 -1;25499 -1;2555\
    7 -1;25586 -1;25605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04855 R001.0591;16751 R001.0592;16840 R001.0545;18252 R001.0576;18343 R001.0546;21708 R001.059\
    3;21733 R001.0549;22357 R001.0578;22435 R001.0550;18261 R001.0594;18358 R001.0553;22365 R001.0\
    580;22452 R001.0554;22374 R001.0595;22461 R001.0557;24412 R001.0582;24436 R001.0558;24570 R001\
    .0596;24608 R001.0561;24986 R001.0584;25024 R001.0562;25238 R001.0597;25278 R001.0565;25480 R0\
    01.0586;25538 R001.0566;24996 R001.0598;25034 R001.0569;25489 R001.0588;25547 R001.0570;25499 \
    R001.0599;25557 R001.0573;25586 R001.0590;25605 R001.0574"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (874821) 67108864, degreeTerms% "04852 1;0485\
    5 -1;16751 -1;16840 -1;18252 -1;18343 -1;21708 -1;21733 -1;22357 -1;22435 -1;18261 -1;1835\
    8 -1;22365 -1;22452 -1;22374 -1;22461 -1;24412 -1;24436 -1;24570 -1;24608 -1;24986 -1;2502\
    4 -1;25238 -1;25278 -1;25480 -1;25538 -1;24996 -1;25034 -1;25489 -1;25547 -1;25499 -1;2555\
    7 -1;25586 -1;25605 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04852 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (982251) 67108864, degreeTerms% "04852 1;0485\
    4 -1;16758 -1;16846 -1;21715 -1;21739 -1;18261 -2;18358 -2;22365 -2;22452 -2;22374 -1;2246\
    1 -1;24412 -1;24436 -1;24584 -1;24614 -1;25246 -1;25286 -1;24996 -2;25034 -2;25489 -2;2554\
    7 -2;25499 -1;25557 -1;25586 -1;25605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04854 P003.1074;16758 R001.0600;16846 R001.0551;21715 R001.0579;21739 R001.0552;18261 R001.059\
    4;18358 R001.0553;22365 R001.0580;22452 R001.0554;18261 R001.0601;18358 R001.0555;22365 R001.0\
    581;22452 R001.0556;22374 R001.0595;22461 R001.0557;24412 R001.0582;24436 R001.0558;24584 R001\
    .0602;24614 R001.0567;25246 R001.0587;25286 R001.0568;24996 R001.0598;25034 R001.0569;25489 R0\
    01.0588;25547 R001.0570;24996 R001.0603;25034 R001.0571;25489 R001.0589;25547 R001.0572;25499 \
    R001.0599;25557 R001.0573;25586 R001.0590;25605 R001.0574"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04852 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1498743) 67108864, degreeTerms% "04852 1;04853 \
    -1;24139 -1;24455 -1;24562 -1;24599 -1;24570 -2;24608 -2;24986 -2;25024 -2;25238 -1;25278 -1;2\
    5480 -1;25538 -1;24584 -1;24614 -1;25246 -1;25286 -1;24996 -2;25034 -2;25489 -2;25547 -2;2549\
    9 -1;25557 -1;25586 -1;25605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04853 P003.1074;24139 R001.0604;24455 R001.0559;24562 R001.0583;24599 R001.0560;24570 R001.059\
    6;24608 R001.0561;24986 R001.0584;25024 R001.0562;24570 R001.0605;24608 R001.0563;24986 R001.0\
    585;25024 R001.0564;25238 R001.0597;25278 R001.0565;25480 R001.0586;25538 R001.0566;24584 R001\
    .0602;24614 R001.0567;25246 R001.0587;25286 R001.0568;24996 R001.0598;25034 R001.0569;25489 R0\
    01.0588;25547 R001.0570;24996 R001.0603;25034 R001.0571;25489 R001.0589;25547 R001.0572;25499 \
    R001.0599;25557 R001.0573;25586 R001.0590;25605 R001.0574"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02445 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (155849) 67108864, degreeTerms% "02445 1;0244\
    8 -1;04862 -1;07307 -2;10062 -1;07342 -2;10076 -2;12455 -2;13157 -2;10149 -1;13252 -2;1456\
    2 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02448 P003.1073;04862 P003.1074;07307 P003.1075;07307 P003.1076;10062 P003.1077;07342 P003.107\
    8;10076 P003.1079;12455 P003.1080;13157 P003.1081;07342 P003.1082;12455 P003.1083;10076 P003.1\
    084;13157 P003.1085;10149 P003.1086;13252 P003.1087;13252 P003.1088;14562 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02445 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-39653) 16777216, degreeTerms% "02445 1;0244\
    7 -1;06092 -1;07307 -1;09623 -1;10062 -1;09630 -1;10076 -1;12842 -2;13157 -2;12347 -1;1245\
    5 -1;12893 -1;13252 -1;14501 -1;14562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02447 P003.1105;06092 P003.1090;07307 P003.1075;09623 P003.1091;10062 P003.1077;09630 P003.109\
    2;10076 P003.1079;12842 P003.1093;13157 P003.1081;12347 P003.1094;12455 P003.1083;12842 P003.1\
    095;13157 P003.1085;12893 P003.1096;13252 P003.1087;14501 P003.1097;14562 P003.1089"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02445 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-39653) 16777216, degreeTerms% "02445 1;0244\
    7 -1;06092 -1;07307 -1;09623 -1;10062 -1;12347 -1;12455 -1;12842 -2;13157 -2;09630 -1;1007\
    6 -1;12893 -1;13252 -1;14501 -1;14562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02447 P003.1105;06092 P003.1090;07307 P003.1075;09623 P003.1091;10062 P003.1077;09630 P003.109\
    2;10076 P003.1079;12842 P003.1093;13157 P003.1081;12347 P003.1094;12455 P003.1083;12842 P003.1\
    095;13157 P003.1085;12893 P003.1096;13252 P003.1087;14501 P003.1097;14562 P003.1089"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02445 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-29635) 16777216, degreeTerms% "02445 1;02446 -\
    1;06180 -1;07342 -1;09630 -1;10076 -1;12347 -1;12455 -1;12842 -1;13157 -1;09677 -1;10149 -1;12\
    893 -2;13252 -2;14501 -1;14562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02446 P003.1105;06180 P003.1106;07342 P003.1078;09630 P003.1092;10076 P003.1079;12347 P003.110\
    0;12455 P003.1080;12842 P003.1093;13157 P003.1081;09677 P003.1104;10149 P003.1086;12893 P003.1\
    096;13252 P003.1087;12893 P003.1102;13252 P003.1088;14501 P003.1097;14562 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02445 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-29635) 16777216, degreeTerms% "02445 1;02446 -\
    1;06180 -1;07342 -1;12347 -1;12455 -1;09630 -1;10076 -1;12842 -1;13157 -1;09677 -1;10149 -1;12\
    893 -2;13252 -2;14501 -1;14562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02446 P003.1105;06180 P003.1106;07342 P003.1078;09630 P003.1092;10076 P003.1079;12347 P003.110\
    0;12455 P003.1080;12842 P003.1093;13157 P003.1081;09677 P003.1104;10149 P003.1086;12893 P003.1\
    096;13252 P003.1087;12893 P003.1102;13252 P003.1088;14501 P003.1097;14562 P003.1089"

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
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04858 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1837) 4194304, degreeTerms% "04858 1;04862 -1;1\
    6204 -1;16835 -2;18344 -1;16842 -2;18346 -2;21734 -2;22437 -2;18359 -1;22454 -2;24437 -1;2445\
    6 -1;24601 -2;25025 -1;24610 -2;25026 -2;25279 -2;25539 -2;25035 -1;25549 -2;25606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04862 P003.1074;16204 R001.0543;16835 R001.0544;16835 R001.0545;18344 R001.0546;16842 R001.054\
    7;18346 R001.0548;21734 R001.0549;22437 R001.0550;16842 R001.0551;21734 R001.0552;18346 R001.0\
    553;22437 R001.0554;18359 R001.0555;22454 R001.0556;22454 R001.0557;24437 R001.0558;24456 R001\
    .0606;24601 R001.0560;24601 R001.0561;25025 R001.0562;24610 R001.0607;25026 R001.0564;25279 R0\
    01.0565;25539 R001.0566;24610 R001.0567;25279 R001.0568;25026 R001.0569;25539 R001.0570;25035 \
    R001.0571;25549 R001.0572;25549 R001.0573;25606 R001.0574"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04858 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (21585) 4194304, degreeTerms% "04858 1;0486\
    1 -1;16745 -1;16835 -1;18253 -1;18344 -1;18254 -1;18346 -1;22358 -2;22437 -2;21709 -1;2173\
    4 -1;22367 -1;22454 -1;24413 -1;24437 -1;24563 -1;24601 -1;24987 -1;25025 -1;24988 -1;2502\
    6 -1;25481 -2;25539 -2;25239 -1;25279 -1;25491 -1;25549 -1;25587 -1;25606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04861 R001.0608;16745 R001.0575;16835 R001.0544;18253 R001.0576;18344 R001.0546;18254 R001.057\
    7;18346 R001.0548;22358 R001.0578;22437 R001.0550;21709 R001.0579;21734 R001.0552;22358 R001.0\
    580;22437 R001.0554;22367 R001.0581;22454 R001.0556;24413 R001.0582;24437 R001.0558;24563 R001\
    .0583;24601 R001.0560;24987 R001.0584;25025 R001.0562;24988 R001.0585;25026 R001.0564;25481 R0\
    01.0586;25539 R001.0566;25239 R001.0587;25279 R001.0568;25481 R001.0588;25539 R001.0570;25491 \
    R001.0589;25549 R001.0572;25587 R001.0590;25606 R001.0574"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04858 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (21585) 4194304, degreeTerms% "04858 1;0486\
    1 -1;16745 -1;16835 -1;18253 -1;18344 -1;21709 -1;21734 -1;22358 -2;22437 -2;18254 -1;1834\
    6 -1;22367 -1;22454 -1;24413 -1;24437 -1;24563 -1;24601 -1;24987 -1;25025 -1;25239 -1;2527\
    9 -1;25481 -2;25539 -2;24988 -1;25026 -1;25491 -1;25549 -1;25587 -1;25606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04861 R001.0608;16745 R001.0575;16835 R001.0544;18253 R001.0576;18344 R001.0546;18254 R001.057\
    7;18346 R001.0548;22358 R001.0578;22437 R001.0550;21709 R001.0579;21734 R001.0552;22358 R001.0\
    580;22437 R001.0554;22367 R001.0581;22454 R001.0556;24413 R001.0582;24437 R001.0558;24563 R001\
    .0583;24601 R001.0560;24987 R001.0584;25025 R001.0562;24988 R001.0585;25026 R001.0564;25481 R0\
    01.0586;25539 R001.0566;25239 R001.0587;25279 R001.0568;25481 R001.0588;25539 R001.0570;25491 \
    R001.0589;25549 R001.0572;25587 R001.0590;25606 R001.0574"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04858 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (52155) 33554432, degreeTerms% "04858 1;0486\
    0 -1;16753 -1;16842 -1;18254 -1;18346 -1;21709 -1;21734 -1;22358 -1;22437 -1;18262 -1;1835\
    9 -1;22367 -2;22454 -2;24413 -1;24437 -1;24573 -1;24610 -1;24988 -1;25026 -1;25239 -1;2527\
    9 -1;25481 -1;25539 -1;24997 -1;25035 -1;25491 -2;25549 -2;25587 -1;25606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04860 R001.0608;16753 R001.0609;16842 R001.0547;18254 R001.0577;18346 R001.0548;21709 R001.059\
    3;21734 R001.0549;22358 R001.0578;22437 R001.0550;18262 R001.0601;18359 R001.0555;22367 R001.0\
    581;22454 R001.0556;22367 R001.0595;22454 R001.0557;24413 R001.0582;24437 R001.0558;24573 R001\
    .0605;24610 R001.0607;24988 R001.0585;25026 R001.0564;25239 R001.0597;25279 R001.0565;25481 R0\
    01.0586;25539 R001.0566;24997 R001.0603;25035 R001.0571;25491 R001.0589;25549 R001.0572;25491 \
    R001.0599;25549 R001.0573;25587 R001.0590;25606 R001.0574"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04320


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04858 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (52155) 33554432, degreeTerms% "04858 1;0486\
    0 -1;16753 -1;16842 -1;21709 -1;21734 -1;18254 -1;18346 -1;22358 -1;22437 -1;18262 -1;1835\
    9 -1;22367 -2;22454 -2;24413 -1;24437 -1;24573 -1;24610 -1;25239 -1;25279 -1;24988 -1;2502\
    6 -1;25481 -1;25539 -1;24997 -1;25035 -1;25491 -2;25549 -2;25587 -1;25606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04860 R001.0608;16753 R001.0609;16842 R001.0547;18254 R001.0577;18346 R001.0548;21709 R001.059\
    3;21734 R001.0549;22358 R001.0578;22437 R001.0550;18262 R001.0601;18359 R001.0555;22367 R001.0\
    581;22454 R001.0556;22367 R001.0595;22454 R001.0557;24413 R001.0582;24437 R001.0558;24573 R001\
    .0605;24610 R001.0607;24988 R001.0585;25026 R001.0564;25239 R001.0597;25279 R001.0565;25481 R0\
    01.0586;25539 R001.0566;24997 R001.0603;25035 R001.0571;25491 R001.0589;25549 R001.0572;25491 \
    R001.0599;25549 R001.0573;25587 R001.0590;25606 R001.0574"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04858 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-383765) 67108864, degreeTerms% "04858 1;04859 -\
    1;24140 -1;24456 -1;24563 -2;24601 -2;24987 -1;25025 -1;24573 -2;24610 -2;24988 -2;25026 -2;25\
    239 -2;25279 -2;25481 -2;25539 -2;24997 -1;25035 -1;25491 -2;25549 -2;25587 -1;25606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04859 P003.1074;24140 R001.0604;24456 R001.0606;24563 R001.0583;24601 R001.0560;24563 R001.059\
    6;24601 R001.0561;24987 R001.0584;25025 R001.0562;24573 R001.0605;24610 R001.0607;24988 R001.0\
    585;25026 R001.0564;25239 R001.0597;25279 R001.0565;25481 R001.0586;25539 R001.0566;24573 R001\
    .0602;24610 R001.0567;25239 R001.0587;25279 R001.0568;24988 R001.0598;25026 R001.0569;25481 R0\
    01.0588;25539 R001.0570;24997 R001.0603;25035 R001.0571;25491 R001.0589;25549 R001.0572;25491 \
    R001.0599;25549 R001.0573;25587 R001.0590;25606 R001.0574"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02457 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-550031) 67108864, degreeTerms% "02457 1;02460 -\
    1;04867 -1;07313 -2;07335 -2;10083 -4;12459 -1;13163 -2;12480 -1;13245 -2;14567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02460 P003.1073;04867 P003.1074;07313 P003.1075;07335 P003.1076;10083 P003.1077;07335 P003.107\
    8;10083 P003.1079;12459 P003.1080;13163 P003.1081;07313 P003.1082;12480 P003.1083;10083 P003.1\
    107;13245 P003.1085;10083 P003.1108;13245 P003.1087;13163 P003.1088;14567 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02457 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-233035) 67108864, degreeTerms% "02457 1;02458 -\
    1;06098 -1;07313 -1;09637 -2;10083 -2;12848 -1;13163 -1;12382 -1;12480 -1;12886 -2;13245 -2;14\
    506 -1;14567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02458 P003.1109;06098 P003.1090;07313 P003.1075;09637 P003.1091;10083 P003.1077;09637 P003.109\
    2;10083 P003.1079;12848 P003.1093;13163 P003.1081;12382 P003.1094;12480 P003.1083;12886 P003.1\
    095;13245 P003.1085;12886 P003.1096;13245 P003.1087;14506 P003.1097;14567 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02457 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-141069) 16777216, degreeTerms% "02457 1;02459 -\
    1;06173 -1;07335 -1;09637 -2;10083 -2;12352 -1;12459 -1;12848 -2;13163 -2;12886 -1;13245 -1;14\
    506 -1;14567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02459 P003.1098;06173 P003.1099;07335 P003.1076;09637 P003.1091;10083 P003.1077;12352 P003.110\
    0;12459 P003.1080;12848 P003.1093;13163 P003.1081;09637 P003.1110;10083 P003.1107;12886 P003.1\
    095;13245 P003.1085;12848 P003.1102;13163 P003.1088;14506 P003.1097;14567 P003.1089"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-141069) 16777216, degreeTerms% "02457 1;02459 -\
    1;06173 -1;07335 -1;09637 -2;10083 -2;12352 -1;12459 -1;12848 -2;13163 -2;12886 -1;13245 -1;14\
    506 -1;14567 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02457 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-233035) 67108864, degreeTerms% "02457 1;02458 -\
    1;06098 -1;07313 -1;12382 -1;12480 -1;09637 -2;10083 -2;12886 -2;13245 -2;12848 -1;13163 -1;14\
    506 -1;14567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02458 P003.1109;06098 P003.1090;07313 P003.1075;09637 P003.1091;10083 P003.1077;09637 P003.109\
    2;10083 P003.1079;12848 P003.1093;13163 P003.1081;12382 P003.1094;12480 P003.1083;12886 P003.1\
    095;13245 P003.1085;12886 P003.1096;13245 P003.1087;14506 P003.1097;14567 P003.1089"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04863 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1616885) 33554432, degreeTerms% "04863 1;04867 \
    -1;16205 -1;16836 -2;16841 -2;18347 -4;21735 -1;22438 -2;21740 -1;22453 -2;24438 -1;24457 -1;2\
    4603 -2;24609 -2;25027 -4;25280 -1;25540 -2;25287 -1;25548 -2;25607 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04867 P003.1074;16205 R001.0543;16836 R001.0544;16841 R001.0545;18347 R001.0546;16841 R001.054\
    7;18347 R001.0548;21735 R001.0549;22438 R001.0550;16836 R001.0551;21740 R001.0552;18347 R001.0\
    610;22453 R001.0554;18347 R001.0611;22453 R001.0556;22438 R001.0557;24438 R001.0558;24457 R001\
    .0559;24603 R001.0560;24609 R001.0561;25027 R001.0562;24609 R001.0563;25027 R001.0564;25280 R0\
    01.0565;25540 R001.0566;24603 R001.0612;25287 R001.0568;25027 R001.0613;25548 R001.0570;25027 \
    R001.0614;25548 R001.0572;25540 R001.0573;25607 R001.0574"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04863 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (198503) 67108864, degreeTerms% "04863 1;0486\
    5 -1;16746 -1;16836 -1;18255 -2;18347 -2;22359 -1;22438 -1;21716 -1;21740 -1;22366 -2;2245\
    3 -2;24414 -1;24438 -1;24565 -1;24603 -1;24989 -2;25027 -2;25482 -1;25540 -1;25247 -1;2528\
    7 -1;25490 -2;25548 -2;25588 -1;25607 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04865 R001.0615;16746 R001.0575;16836 R001.0544;18255 R001.0576;18347 R001.0546;18255 R001.057\
    7;18347 R001.0548;22359 R001.0578;22438 R001.0550;21716 R001.0579;21740 R001.0552;22366 R001.0\
    580;22453 R001.0554;22366 R001.0581;22453 R001.0556;24414 R001.0582;24438 R001.0558;24565 R001\
    .0583;24603 R001.0560;24989 R001.0584;25027 R001.0562;24989 R001.0585;25027 R001.0564;25482 R0\
    01.0586;25540 R001.0566;25247 R001.0587;25287 R001.0568;25490 R001.0588;25548 R001.0570;25490 \
    R001.0589;25548 R001.0572;25588 R001.0590;25607 R001.0574"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04863 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (561451) 67108864, degreeTerms% "04863 1;0486\
    6 -1;16752 -1;16841 -1;18255 -2;18347 -2;21710 -1;21735 -1;22359 -2;22438 -2;22366 -1;2245\
    3 -1;24414 -1;24438 -1;24571 -1;24609 -1;24989 -2;25027 -2;25240 -1;25280 -1;25482 -2;2554\
    0 -2;25490 -1;25548 -1;25588 -1;25607 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04866 R001.0591;16752 R001.0592;16841 R001.0545;18255 R001.0576;18347 R001.0546;21710 R001.059\
    3;21735 R001.0549;22359 R001.0578;22438 R001.0550;18255 R001.0616;18347 R001.0610;22366 R001.0\
    580;22453 R001.0554;22359 R001.0595;22438 R001.0557;24414 R001.0582;24438 R001.0558;24571 R001\
    .0596;24609 R001.0561;24989 R001.0584;25027 R001.0562;25240 R001.0597;25280 R001.0565;25482 R0\
    01.0586;25540 R001.0566;24989 R001.0617;25027 R001.0613;25490 R001.0588;25548 R001.0570;25482 \
    R001.0599;25540 R001.0573;25588 R001.0590;25607 R001.0574"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (561451) 67108864, degreeTerms% "04863 1;04866 -\
    1;16752 -1;16841 -1;18255 -2;18347 -2;21710 -1;21735 -1;22359 -2;22438 -2;22366 -1;22453 -1;24\
    414 -1;24438 -1;24571 -1;24609 -1;24989 -2;25027 -2;25240 -1;25280 -1;25482 -2;25540 -2;25490 \
    -1;25548 -1;25588 -1;25607 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04863 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (198503) 67108864, degreeTerms% "04863 1;04865 -\
    1;16746 -1;16836 -1;21716 -1;21740 -1;18255 -2;18347 -2;22366 -2;22453 -2;22359 -1;22438 -1;24\
    414 -1;24438 -1;24565 -1;24603 -1;25247 -1;25287 -1;24989 -2;25027 -2;25490 -2;25548 -2;25482 \
    -1;25540 -1;25588 -1;25607 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04865 R001.0615;16746 R001.0575;16836 R001.0544;18255 R001.0576;18347 R001.0546;18255 R001.057\
    7;18347 R001.0548;22359 R001.0578;22438 R001.0550;21716 R001.0579;21740 R001.0552;22366 R001.0\
    580;22453 R001.0554;22366 R001.0581;22453 R001.0556;24414 R001.0582;24438 R001.0558;24565 R001\
    .0583;24603 R001.0560;24989 R001.0584;25027 R001.0562;24989 R001.0585;25027 R001.0564;25482 R0\
    01.0586;25540 R001.0566;25247 R001.0587;25287 R001.0568;25490 R001.0588;25548 R001.0570;25490 \
    R001.0589;25548 R001.0572;25588 R001.0590;25607 R001.0574"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04863 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-837081) 67108864, degreeTerms% "04863 1;04864 \
    -1;24141 -1;24457 -1;24565 -2;24603 -2;24571 -2;24609 -2;24989 -4;25027 -4;25240 -1;25280 -1;2\
    5482 -2;25540 -2;25247 -1;25287 -1;25490 -2;25548 -2;25588 -1;25607 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04864 P003.1074;24141 R001.0604;24457 R001.0559;24565 R001.0583;24603 R001.0560;24571 R001.059\
    6;24609 R001.0561;24989 R001.0584;25027 R001.0562;24571 R001.0605;24609 R001.0563;24989 R001.0\
    585;25027 R001.0564;25240 R001.0597;25280 R001.0565;25482 R001.0586;25540 R001.0566;24565 R001\
    .0602;24603 R001.0612;25247 R001.0587;25287 R001.0568;24989 R001.0617;25027 R001.0613;25490 R0\
    01.0588;25548 R001.0570;24989 R001.0618;25027 R001.0614;25490 R001.0589;25548 R001.0572;25482 \
    R001.0599;25540 R001.0573;25588 R001.0590;25607 R001.0574"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04868 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-35585) 67108864, degreeTerms% "04868 1;04873 -\
    1;16206 -1;16837 -1;16843 -2;18348 -2;21736 -1;22439 -1;16848 -1;21741 -1;18360 -2;22455 -2;22\
    462 -1;24439 -1;24456 -1;24602 -1;24610 -2;25028 -2;25281 -1;25541 -1;24615 -1;25288 -1;25036 \
    -2;25550 -2;25558 -1;25608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04873 P003.1074;16206 R001.0543;16837 R001.0544;16843 R001.0545;18348 R001.0546;16843 R001.054\
    7;18348 R001.0548;21736 R001.0549;22439 R001.0550;16848 R001.0551;21741 R001.0552;18360 R001.0\
    553;22455 R001.0554;18360 R001.0555;22455 R001.0556;22462 R001.0557;24439 R001.0558;24456 R001\
    .0619;24602 R001.0560;24610 R001.0561;25028 R001.0562;24610 R001.0563;25028 R001.0564;25281 R0\
    01.0565;25541 R001.0566;24615 R001.0612;25288 R001.0568;25036 R001.0569;25550 R001.0570;25036 \
    R001.0571;25550 R001.0572;25558 R001.0573;25608 R001.0574"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04868 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-266899) 67108864, degreeTerms% "04868 1;04872 \
    -1;16747 -1;16837 -1;18256 -2;18348 -2;22360 -1;22439 -1;21717 -1;21741 -1;22368 -2;22455 -2;2\
    4415 -1;24439 -1;24564 -1;24602 -1;24990 -2;25028 -2;25483 -1;25541 -1;25248 -1;25288 -1;2549\
    2 -2;25550 -2;25589 -1;25608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04872 P003.1074;16747 R001.0575;16837 R001.0544;18256 R001.0576;18348 R001.0546;18256 R001.057\
    7;18348 R001.0548;22360 R001.0578;22439 R001.0550;21717 R001.0579;21741 R001.0552;22368 R001.0\
    580;22455 R001.0554;22368 R001.0581;22455 R001.0556;24415 R001.0582;24439 R001.0558;24564 R001\
    .0583;24602 R001.0560;24990 R001.0584;25028 R001.0562;24990 R001.0585;25028 R001.0564;25483 R0\
    01.0586;25541 R001.0566;25248 R001.0587;25288 R001.0568;25492 R001.0588;25550 R001.0570;25492 \
    R001.0589;25550 R001.0572;25589 R001.0590;25608 R001.0574"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04868 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (18959) 1048576, degreeTerms% "04868 1;0487\
    1 -1;16754 -1;16843 -1;18256 -1;18348 -1;21711 -1;21736 -1;22360 -1;22439 -1;18263 -1;1836\
    0 -1;22368 -1;22455 -1;22375 -1;22462 -1;24415 -1;24439 -1;24572 -1;24610 -1;24990 -1;2502\
    8 -1;25241 -1;25281 -1;25483 -1;25541 -1;24998 -1;25036 -1;25492 -1;25550 -1;25500 -1;2555\
    8 -1;25589 -1;25608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04871 R001.0591;16754 R001.0592;16843 R001.0545;18256 R001.0576;18348 R001.0546;21711 R001.059\
    3;21736 R001.0549;22360 R001.0578;22439 R001.0550;18263 R001.0594;18360 R001.0553;22368 R001.0\
    580;22455 R001.0554;22375 R001.0595;22462 R001.0557;24415 R001.0582;24439 R001.0558;24572 R001\
    .0596;24610 R001.0561;24990 R001.0584;25028 R001.0562;25241 R001.0597;25281 R001.0565;25483 R0\
    01.0586;25541 R001.0566;24998 R001.0598;25036 R001.0569;25492 R001.0588;25550 R001.0570;25500 \
    R001.0599;25558 R001.0573;25589 R001.0590;25608 R001.0574"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04336


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04868 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (18959) 1048576, degreeTerms% "04868 1;04871 \
    -1;16754 -1;16843 -1;18256 -1;18348 -1;21711 -1;21736 -1;22360 -1;22439 -1;18263 -1;18360 \
    -1;22368 -1;22455 -1;22375 -1;22462 -1;24415 -1;24439 -1;24572 -1;24610 -1;24990 -1;25028 \
    -1;25241 -1;25281 -1;25483 -1;25541 -1;24998 -1;25036 -1;25492 -1;25550 -1;25500 -1;25558 \
    -1;25589 -1;25608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04871 R001.0591;16754 R001.0592;16843 R001.0545;18256 R001.0576;18348 R001.0546;21711 R001.059\
    3;21736 R001.0549;22360 R001.0578;22439 R001.0550;18263 R001.0594;18360 R001.0553;22368 R001.0\
    580;22455 R001.0554;22375 R001.0595;22462 R001.0557;24415 R001.0582;24439 R001.0558;24572 R001\
    .0596;24610 R001.0561;24990 R001.0584;25028 R001.0562;25241 R001.0597;25281 R001.0565;25483 R0\
    01.0586;25541 R001.0566;24998 R001.0598;25036 R001.0569;25492 R001.0588;25550 R001.0570;25500 \
    R001.0599;25558 R001.0573;25589 R001.0590;25608 R001.0574"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04868 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-640629) 33554432, degreeTerms% "04868 1;04870 -\
    1;16759 -1;16848 -1;21717 -1;21741 -1;18263 -2;18360 -2;22368 -2;22455 -2;22375 -1;22462 -1;24\
    415 -1;24439 -1;24579 -1;24615 -1;25248 -1;25288 -1;24998 -2;25036 -2;25492 -2;25550 -2;25500 \
    -1;25558 -1;25589 -1;25608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04870 P003.1074;16759 R001.0600;16848 R001.0551;21717 R001.0579;21741 R001.0552;18263 R001.059\
    4;18360 R001.0553;22368 R001.0580;22455 R001.0554;18263 R001.0601;18360 R001.0555;22368 R001.0\
    581;22455 R001.0556;22375 R001.0595;22462 R001.0557;24415 R001.0582;24439 R001.0558;24579 R001\
    .0602;24615 R001.0612;25248 R001.0587;25288 R001.0568;24998 R001.0598;25036 R001.0569;25492 R0\
    01.0588;25550 R001.0570;24998 R001.0603;25036 R001.0571;25492 R001.0589;25550 R001.0572;25500 \
    R001.0599;25558 R001.0573;25589 R001.0590;25608 R001.0574"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04868 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-121827) 33554432, degreeTerms% "04868 1;04869 -\
    1;24134 -1;24456 -1;24564 -1;24602 -1;24572 -2;24610 -2;24990 -2;25028 -2;25241 -1;25281 -1;25\
    483 -1;25541 -1;24579 -1;24615 -1;25248 -1;25288 -1;24998 -2;25036 -2;25492 -2;25550 -2;25500 \
    -1;25558 -1;25589 -1;25608 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04869 P003.1074;24134 R001.0604;24456 R001.0619;24564 R001.0583;24602 R001.0560;24572 R001.059\
    6;24610 R001.0561;24990 R001.0584;25028 R001.0562;24572 R001.0605;24610 R001.0563;24990 R001.0\
    585;25028 R001.0564;25241 R001.0597;25281 R001.0565;25483 R001.0586;25541 R001.0566;24579 R001\
    .0602;24615 R001.0612;25248 R001.0587;25288 R001.0568;24998 R001.0598;25036 R001.0569;25492 R0\
    01.0588;25550 R001.0570;24998 R001.0603;25036 R001.0571;25492 R001.0589;25550 R001.0572;25500 \
    R001.0599;25558 R001.0573;25589 R001.0590;25608 R001.0574"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02472 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-164919) 33554432, degreeTerms% "02472 1;02476 -\
    1;04879 -1;07319 -1;07355 -2;10097 -2;12464 -1;13175 -1;07372 -1;12491 -1;10177 -2;13287 -2;13\
    305 -1;14586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02476 P003.1073;04879 P003.1074;07319 P003.1075;07355 P003.1076;10097 P003.1077;07355 P003.107\
    8;10097 P003.1079;12464 P003.1080;13175 P003.1081;07372 P003.1082;12491 P003.1083;10177 P003.1\
    084;13287 P003.1085;10177 P003.1086;13287 P003.1087;13305 P003.1088;14586 P003.1089"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02472 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-419271) 33554432, degreeTerms% "02472 1;02475 -\
    1;06079 -1;07319 -1;09651 -2;10097 -2;12860 -1;13175 -1;12394 -1;12491 -1;12928 -2;13287 -2;14\
    525 -1;14586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02475 P003.1073;06079 P003.1090;07319 P003.1075;09651 P003.1091;10097 P003.1077;09651 P003.109\
    2;10097 P003.1079;12860 P003.1093;13175 P003.1081;12394 P003.1094;12491 P003.1083;12928 P003.1\
    095;13287 P003.1085;12928 P003.1096;13287 P003.1087;14525 P003.1097;14586 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02472 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1061331) 67108864, degreeTerms% "02472 1;02474 \
    -1;06187 -1;07355 -1;09651 -1;10097 -1;12358 -1;12464 -1;12860 -1;13175 -1;09705 -1;10177 -1;1\
    2928 -1;13287 -1;12946 -1;13305 -1;14525 -1;14586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02474 P003.1098;06187 P003.1099;07355 P003.1076;09651 P003.1091;10097 P003.1077;12358 P003.110\
    0;12464 P003.1080;12860 P003.1093;13175 P003.1081;09705 P003.1101;10177 P003.1084;12928 P003.1\
    095;13287 P003.1085;12946 P003.1102;13305 P003.1088;14525 P003.1097;14586 P003.1089"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1061331) 67108864, degreeTerms% "02472 1;02474 \
    -1;06187 -1;07355 -1;09651 -1;10097 -1;12358 -1;12464 -1;12860 -1;13175 -1;09705 -1;10177 -1;1\
    2928 -1;13287 -1;12946 -1;13305 -1;14525 -1;14586 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02472 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-647011) 67108864, degreeTerms% "02472 1;02473 -\
    1;06129 -1;07372 -1;12394 -1;12491 -1;09705 -2;10177 -2;12928 -2;13287 -2;12946 -1;13305 -1;14\
    525 -1;14586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02473 P003.1073;06129 P003.1103;07372 P003.1082;12394 P003.1094;12491 P003.1083;09705 P003.110\
    1;10177 P003.1084;12928 P003.1095;13287 P003.1085;09705 P003.1104;10177 P003.1086;12928 P003.1\
    096;13287 P003.1087;12946 P003.1102;13305 P003.1088;14525 P003.1097;14586 P003.1089"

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
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04874 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1214313) 67108864, degreeTerms% "04874 1;04879 \
    -1;16207 -1;16838 -1;16845 -2;18350 -2;21737 -1;22441 -1;16849 -1;21743 -1;18364 -2;22460 -2;2\
    2464 -1;24443 -1;24458 -1;24605 -1;24613 -2;25032 -2;25284 -1;25545 -1;24618 -1;25293 -1;2504\
    1 -2;25556 -2;25562 -1;25613 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04879 P003.1074;16207 R001.0543;16838 R001.0544;16845 R001.0545;18350 R001.0546;16845 R001.054\
    7;18350 R001.0548;21737 R001.0549;22441 R001.0550;16849 R001.0551;21743 R001.0552;18364 R001.0\
    553;22460 R001.0554;18364 R001.0555;22460 R001.0556;22464 R001.0557;24443 R001.0558;24458 R001\
    .0559;24605 R001.0560;24613 R001.0561;25032 R001.0562;24613 R001.0563;25032 R001.0564;25284 R0\
    01.0565;25545 R001.0566;24618 R001.0567;25293 R001.0568;25041 R001.0569;25556 R001.0570;25041 \
    R001.0571;25556 R001.0572;25562 R001.0573;25613 R001.0574"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04874 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (52991) 33554432, degreeTerms% "04874 1;0487\
    8 -1;16748 -1;16838 -1;18258 -2;18350 -2;22362 -1;22441 -1;21719 -1;21743 -1;22373 -2;2246\
    0 -2;24419 -1;24443 -1;24567 -1;24605 -1;24994 -2;25032 -2;25487 -1;25545 -1;25253 -1;2529\
    3 -1;25498 -2;25556 -2;25594 -1;25613 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04878 P003.1074;16748 R001.0575;16838 R001.0544;18258 R001.0576;18350 R001.0546;18258 R001.057\
    7;18350 R001.0548;22362 R001.0578;22441 R001.0550;21719 R001.0579;21743 R001.0552;22373 R001.0\
    580;22460 R001.0554;22373 R001.0581;22460 R001.0556;24419 R001.0582;24443 R001.0558;24567 R001\
    .0583;24605 R001.0560;24994 R001.0584;25032 R001.0562;24994 R001.0585;25032 R001.0564;25487 R0\
    01.0586;25545 R001.0566;25253 R001.0587;25293 R001.0568;25498 R001.0588;25556 R001.0570;25498 \
    R001.0589;25556 R001.0572;25594 R001.0590;25613 R001.0574"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04874 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (265991) 67108864, degreeTerms% "04874 1;04877 -\
    1;16757 -1;16845 -1;18258 -1;18350 -1;21712 -1;21737 -1;22362 -1;22441 -1;18267 -1;18364 -1;22\
    373 -1;22460 -1;22377 -1;22464 -1;24419 -1;24443 -1;24577 -1;24613 -1;24994 -1;25032 -1;25244 \
    -1;25284 -1;25487 -1;25545 -1;25003 -1;25041 -1;25498 -1;25556 -1;25504 -1;25562 -1;25594 -1;2\
    5613 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04877 R001.0591;16757 R001.0592;16845 R001.0545;18258 R001.0576;18350 R001.0546;21712 R001.059\
    3;21737 R001.0549;22362 R001.0578;22441 R001.0550;18267 R001.0594;18364 R001.0553;22373 R001.0\
    580;22460 R001.0554;22377 R001.0595;22464 R001.0557;24419 R001.0582;24443 R001.0558;24577 R001\
    .0596;24613 R001.0561;24994 R001.0584;25032 R001.0562;25244 R001.0597;25284 R001.0565;25487 R0\
    01.0586;25545 R001.0566;25003 R001.0598;25041 R001.0569;25498 R001.0588;25556 R001.0570;25504 \
    R001.0599;25562 R001.0573;25594 R001.0590;25613 R001.0574"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (265991) 67108864, degreeTerms% "04874 1;04877 -\
    1;16757 -1;16845 -1;18258 -1;18350 -1;21712 -1;21737 -1;22362 -1;22441 -1;18267 -1;18364 -1;22\
    373 -1;22460 -1;22377 -1;22464 -1;24419 -1;24443 -1;24577 -1;24613 -1;24994 -1;25032 -1;25244 \
    -1;25284 -1;25487 -1;25545 -1;25003 -1;25041 -1;25498 -1;25556 -1;25504 -1;25562 -1;25594 -1;2\
    5613 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04874 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-67259) 33554432, degreeTerms% "04874 1;04876 -\
    1;16760 -1;16849 -1;21719 -1;21743 -1;18267 -2;18364 -2;22373 -2;22460 -2;22377 -1;22464 -1;24\
    419 -1;24443 -1;24586 -1;24618 -1;25253 -1;25293 -1;25003 -2;25041 -2;25498 -2;25556 -2;25504 \
    -1;25562 -1;25594 -1;25613 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04876 P003.1074;16760 R001.0600;16849 R001.0551;21719 R001.0579;21743 R001.0552;18267 R001.059\
    4;18364 R001.0553;22373 R001.0580;22460 R001.0554;18267 R001.0601;18364 R001.0555;22373 R001.0\
    581;22460 R001.0556;22377 R001.0595;22464 R001.0557;24419 R001.0582;24443 R001.0558;24586 R001\
    .0602;24618 R001.0567;25253 R001.0587;25293 R001.0568;25003 R001.0598;25041 R001.0569;25498 R0\
    01.0588;25556 R001.0570;25003 R001.0603;25041 R001.0571;25498 R001.0589;25556 R001.0572;25504 \
    R001.0599;25562 R001.0573;25594 R001.0590;25613 R001.0574"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04874 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-88163) 67108864, degreeTerms% "04874 1;04875 -\
    1;24142 -1;24458 -1;24567 -1;24605 -1;24577 -2;24613 -2;24994 -2;25032 -2;25244 -1;25284 -1;25\
    487 -1;25545 -1;24586 -1;24618 -1;25253 -1;25293 -1;25003 -2;25041 -2;25498 -2;25556 -2;25504 \
    -1;25562 -1;25594 -1;25613 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04875 P003.1074;24142 R001.0604;24458 R001.0559;24567 R001.0583;24605 R001.0560;24577 R001.059\
    6;24613 R001.0561;24994 R001.0584;25032 R001.0562;24577 R001.0605;24613 R001.0563;24994 R001.0\
    585;25032 R001.0564;25244 R001.0597;25284 R001.0565;25487 R001.0586;25545 R001.0566;24586 R001\
    .0602;24618 R001.0567;25253 R001.0587;25293 R001.0568;25003 R001.0598;25041 R001.0569;25498 R0\
    01.0588;25556 R001.0570;25003 R001.0603;25041 R001.0571;25498 R001.0589;25556 R001.0572;25504 \
    R001.0599;25562 R001.0573;25594 R001.0590;25613 R001.0574"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02488 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1060695) 67108864, degreeTerms% "02488 1;0\
    2492 -1;04885 -1;07324 -1;07349 -2;10111 -2;12470 -1;13188 -1;07384 -1;12485 -1;10163 -2;1\
    3266 -2;13318 -1;14592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02492 P003.1073;04885 P003.1074;07324 P003.1075;07349 P003.1076;10111 P003.1077;07349 P003.107\
    8;10111 P003.1079;12470 P003.1080;13188 P003.1081;07384 P003.1082;12485 P003.1083;10163 P003.1\
    084;13266 P003.1085;10163 P003.1086;13266 P003.1087;13318 P003.1088;14592 P003.1089"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02488 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2242431) 67108864, degreeTerms% "02488 1;0\
    2491 -1;06104 -1;07324 -1;09665 -2;10111 -2;12873 -1;13188 -1;12388 -1;12485 -1;12907 -2;1\
    3266 -2;14531 -1;14592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02491 P003.1073;06104 P003.1090;07324 P003.1075;09665 P003.1091;10111 P003.1077;09665 P003.109\
    2;10111 P003.1079;12873 P003.1093;13188 P003.1081;12388 P003.1094;12485 P003.1083;12907 P003.1\
    095;13266 P003.1085;12907 P003.1096;13266 P003.1087;14531 P003.1097;14592 P003.1089"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04336
end
end
end
