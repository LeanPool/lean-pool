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
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P004
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P005
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R001
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R002
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum2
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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000

public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P000
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R000
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P003

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0072 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04608


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04961 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-92205) 33554432, degreeTerms% "04961 1;0496\
    6 -1;16256 -1;16902 -1;18011 -1;18445 -1;17026 -1;18456 -1;21918 -1;22537 -1;22031 -1;2215\
    6 -1;22657 -1;22722 -1;24698 -1;25754 -1;26505 -1;26560 -1;18211 -1;22167 -1;25636 -1;2577\
    2 -1;19044 -1;22740 -1;26022 -1;26593 -1;27416 -1;27439 -1;27544 -1;27599 -1;27506 -1;2760\
    6 -1;27686 -1;27721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04966 R002.0695;16256 R002.0728;16902 R002.0697;18011 R002.0729;18445 R002.0699;17026 R002.073\
    0;18456 R002.0701;21918 R002.0731;22537 R002.0703;22031 R002.0732;22156 R002.0705;22657 R002.0\
    733;22722 R002.0707;24698 R002.0734;25754 R002.0709;26505 R002.0735;26560 R002.0711;18211 R002\
    .0736;22167 R002.0713;25636 R002.0737;25772 R002.0715;19044 R002.0738;22740 R002.0717;26022 R0\
    02.0739;26593 R002.0719;27416 R002.0740;27439 R002.0721;27544 R002.0741;27599 R002.0723;27506 \
    R002.0742;27606 R002.0725;27686 R002.0743;27721 R002.0727"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04961 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1410705) 67108864, degreeTerms% "04961 1;04965 -\
    1;16681 -1;17018 -1;18011 -1;18445 -1;21789 -1;21908 -1;21918 -1;22537 -1;18923 -1;19029 -1;22\
    657 -1;22722 -1;25962 -1;25997 -1;26505 -1;26560 -1;24471 -1;24693 -1;25636 -1;25772 -1;25974 \
    -1;26538 -1;26022 -1;26593 -1;27458 -1;27499 -1;27544 -1;27599 -1;27630 -1;27679 -1;27686 -1;2\
    7721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04965 R002.0695;16681 R002.0744;17018 R002.0698;18011 R002.0729;18445 R002.0699;21789 R002.074\
    5;21908 R002.0702;21918 R002.0731;22537 R002.0703;18923 R002.0746;19029 R002.0706;22657 R002.0\
    733;22722 R002.0707;25962 R002.0747;25997 R002.0710;26505 R002.0735;26560 R002.0711;24471 R002\
    .0767;24693 R002.0714;25636 R002.0737;25772 R002.0715;25974 R002.0749;26538 R002.0718;26022 R0\
    02.0739;26593 R002.0719;27458 R002.0764;27499 R002.0722;27544 R002.0741;27599 R002.0723;27630 \
    R002.0751;27679 R002.0726;27686 R002.0743;27721 R002.0727"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04961 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (438265) 67108864, degreeTerms% "04961 1;0496\
    4 -1;16674 -1;17996 -1;17026 -1;18456 -1;21789 -1;21908 -1;21918 -1;22537 -1;24463 -1;2562\
    6 -1;24698 -1;25754 -1;25962 -1;25997 -1;26505 -1;26560 -1;18931 -1;22667 -1;19044 -1;2274\
    0 -1;25974 -1;26538 -1;26022 -1;26593 -1;27450 -1;27551 -1;27506 -1;27606 -1;27630 -1;2767\
    9 -1;27686 -1;27721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04964 R002.0695;16674 R002.0752;17996 R002.0700;17026 R002.0730;18456 R002.0701;21789 R002.074\
    5;21908 R002.0702;21918 R002.0731;22537 R002.0703;24463 R002.0768;25626 R002.0708;24698 R002.0\
    734;25754 R002.0709;25962 R002.0747;25997 R002.0710;26505 R002.0735;26560 R002.0711;18931 R002\
    .0754;22667 R002.0716;19044 R002.0738;22740 R002.0717;25974 R002.0749;26538 R002.0718;26022 R0\
    02.0739;26593 R002.0719;27450 R002.0755;27551 R002.0724;27506 R002.0742;27606 R002.0725;27630 \
    R002.0751;27679 R002.0726;27686 R002.0743;27721 R002.0727"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04961 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (323319) 8388608, degreeTerms% "04961 1;0496\
    3 -1;17968 -1;18206 -1;22031 -1;22156 -1;18923 -1;19029 -1;22657 -1;22722 -1;24463 -1;2562\
    6 -1;24698 -1;25754 -1;25962 -1;25997 -1;26505 -1;26560 -1;27395 -1;27408 -1;27416 -1;2743\
    9 -1;27458 -1;27499 -1;27544 -1;27599 -1;27450 -1;27551 -1;27506 -1;27606 -1;27630 -1;2767\
    9 -1;27686 -1;27721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04963 R002.0695;17968 R002.0756;18206 R002.0704;22031 R002.0732;22156 R002.0705;18923 R002.074\
    6;19029 R002.0706;22657 R002.0733;22722 R002.0707;24463 R002.0768;25626 R002.0708;24698 R002.0\
    734;25754 R002.0709;25962 R002.0747;25997 R002.0710;26505 R002.0735;26560 R002.0711;27395 R002\
    .0769;27408 R002.0720;27416 R002.0740;27439 R002.0721;27458 R002.0764;27499 R002.0722;27544 R0\
    02.0741;27599 R002.0723;27450 R002.0755;27551 R002.0724;27506 R002.0742;27606 R002.0725;27630 \
    R002.0751;27679 R002.0726;27686 R002.0743;27721 R002.0727"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04961 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-556397) 33554432, degreeTerms% "04961 1;04962 -\
    1;17974 -1;22040 -1;18211 -1;22167 -1;24471 -1;24693 -1;25636 -1;25772 -1;18931 -1;22667 -1;19\
    044 -1;22740 -1;25974 -1;26538 -1;26022 -1;26593 -1;27395 -1;27408 -1;27416 -1;27439 -1;27458 \
    -1;27499 -1;27544 -1;27599 -1;27450 -1;27551 -1;27506 -1;27606 -1;27630 -1;27679 -1;27686 -1;2\
    7721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04962 R002.0695;17974 R002.0758;22040 R002.0712;18211 R002.0736;22167 R002.0713;24471 R002.076\
    7;24693 R002.0714;25636 R002.0737;25772 R002.0715;18931 R002.0754;22667 R002.0716;19044 R002.0\
    738;22740 R002.0717;25974 R002.0749;26538 R002.0718;26022 R002.0739;26593 R002.0719;27395 R002\
    .0769;27408 R002.0720;27416 R002.0740;27439 R002.0721;27458 R002.0764;27499 R002.0722;27544 R0\
    02.0741;27599 R002.0723;27450 R002.0755;27551 R002.0724;27506 R002.0742;27606 R002.0725;27630 \
    R002.0751;27679 R002.0726;27686 R002.0743;27721 R002.0727"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-12503719) 67108864, degreeTerms% "00001 1;0000\
    2 -1;00027 -1;00074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00002 P001.0469;00027 P001.0470;00074 P001.0443"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1160419) 8388608, degreeTerms% "00001 1;00006 -\
    1;00017 -1;00074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00006 P001.0469;00017 P001.0442;00074 P001.0443"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-144333) 16777216, degreeTerms% "00013 1;00028 -\
    1;00114 -1;00402 -1;00270 -1;00576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00028 P001.0442;00114 P001.0471;00270 P001.0445;00402 P001.0472;00576 P001.0447"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-14699699) 67108864, degreeTerms% "00013 1;0001\
    4 -1;00225 -1;00402 -1;00471 -1;00576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00014 P001.0442;00225 P001.0450;00402 P001.0472;00471 P001.0446;00576 P001.0447"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1608243) 67108864, degreeTerms% "00013 1;00018 -\
    1;00162 -1;00270 -1;00471 -1;00576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00018 P001.0442;00162 P001.0444;00270 P001.0445;00471 P001.0446;00576 P001.0447"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (854729) 67108864, degreeTerms% "00219 1;00238 -\
    1;00808 -1;01379 -1;01241 -1;02152 -1;01955 -1;02723 -1;02240 -1;03058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00238 P001.0464;00808 P001.0452;01241 P001.0453;01379 P001.0454;02152 P001.0455;01955 P001.045\
    6;02240 P001.0457;02723 P001.0458;03058 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4953831) 67108864, degreeTerms% "00219 1;0022\
    2 -1;01083 -1;01379 -1;01904 -1;02152 -1;02521 -1;02723 -1;02773 -1;03058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00222 P001.0464;01083 P001.0460;01379 P001.0454;01904 P002.0640;02152 P001.0455;02521 P001.047\
    3;02723 P001.0458;02773 P001.0463;03058 P001.0459"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-6913747) 67108864, degreeTerms% "00219 1;0022\
    8 -1;00861 -1;01241 -1;01904 -1;02152 -1;01410 -1;02240 -1;02773 -1;03058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00228 P001.0464;00861 P002.0641;01241 P001.0453;01904 P002.0640;02152 P001.0455;01410 P001.046\
    6;02240 P001.0457;02773 P001.0463;03058 P001.0459"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (337403) 4194304, degreeTerms% "00219 1;0022\
    0 -1;01000 -1;01955 -1;02521 -1;02723 -1;01410 -1;02240 -1;02773 -1;03058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00220 P001.0464;01000 P001.0474;01955 P001.0456;01410 P001.0466;02240 P001.0457;02521 P001.047\
    3;02723 P001.0458;02773 P001.0463;03058 P001.0459"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01076 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1950609) 67108864, degreeTerms% "01076 1;01090 \
    -1;03925 -1;05452 -1;04247 -1;06301 -1;05145 -1;08276 -1;05866 -1;08763 -1;06025 -1;09577 -1;0\
    6362 -1;09734 -1;08644 -1;10011 -1;08902 -1;10206 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01090 P001.0608;03925 P001.0609;04247 P001.0610;05145 P001.0611;05866 P001.0612;05452 P002.064\
    6;06301 P001.0614;08276 R001.0460;08763 P001.0616;06025 P001.0617;06362 P001.0618;08644 P001.0\
    619;08902 P001.0620;09577 P001.0621;09734 P001.0622;10011 P001.0623;10206 P001.0624"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01076 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-9269869) 67108864, degreeTerms% "01076 1;0\
    1078 -1;04973 -1;05452 -1;06002 -1;06301 -1;07095 -1;08276 -1;08572 -1;08763 -1;09495 -1;0\
    9577 -1;09601 -1;09734 -1;09794 -1;10011 -1;10045 -1;10206 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01078 P001.0608;04973 P001.0637;05452 P002.0646;06002 R002.0693;06301 P001.0614;07095 P001.063\
    4;08276 R001.0460;08572 P001.0628;08763 P001.0616;09495 P002.0643;09577 P001.0621;09601 P002.0\
    642;09734 P001.0622;09794 P002.0647;10011 P001.0623;10045 P001.0632;10206 P001.0624"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04624


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01076 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-955995) 33554432, degreeTerms% "01076 1;01085 -\
    1;03962 -1;04247 -1;06002 -1;06301 -1;05193 -1;05866 -1;08572 -1;08763 -1;05467 -1;06362 -1;09\
    601 -1;09734 -1;08333 -1;08902 -1;10045 -1;10206 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01085 P001.0608;03962 R002.0694;04247 P001.0610;05193 P001.0626;05866 P001.0612;06002 R002.069\
    3;06301 P001.0614;08572 P001.0628;08763 P001.0616;05467 P001.0629;06362 P001.0618;08333 P001.0\
    630;08902 P001.0620;09601 P002.0642;09734 P001.0622;10045 P001.0632;10206 P001.0624"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01076 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4197727) 67108864, degreeTerms% "01076 1;01081 \
    -1;04742 -1;05145 -1;07095 -1;08276 -1;05193 -1;05866 -1;08572 -1;08763 -1;07074 -1;08644 -1;0\
    9794 -1;10011 -1;08333 -1;08902 -1;10045 -1;10206 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01081 P001.0608;04742 P001.0633;05145 P001.0611;05193 P001.0626;05866 P001.0612;07095 P001.063\
    4;08276 R001.0460;08572 P001.0628;08763 P001.0616;07074 P001.0635;08644 P001.0619;08333 P001.0\
    630;08902 P001.0620;09794 P002.0647;10011 P001.0623;10045 P001.0632;10206 P001.0624"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01076 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (2078087) 67108864, degreeTerms% "01076 1;01077 -\
    1;04938 -1;06025 -1;09495 -1;09577 -1;05467 -1;06362 -1;09601 -1;09734 -1;07074 -1;08644 -1;09\
    794 -1;10011 -1;08333 -1;08902 -1;10045 -1;10206 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01077 P001.0608;04938 P002.0644;06025 P001.0617;05467 P001.0629;06362 P001.0618;07074 P001.063\
    5;08644 P001.0619;08333 P001.0630;08902 P001.0620;09495 P002.0643;09577 P001.0621;09601 P002.0\
    642;09734 P001.0622;09794 P002.0647;10011 P001.0623;10045 P001.0632;10206 P001.0624"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04968 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1367181) 33554432, degreeTerms% "04968 1;04974 -\
    1;16249 -1;16908 -1;17021 -1;18446 -1;18004 -1;18461 -1;21911 -1;22538 -1;18207 -1;22160 -1;19\
    032 -1;22726 -1;25628 -1;25755 -1;25999 -1;26561 -1;22046 -1;22178 -1;24683 -1;25773 -1;22676 \
    -1;22753 -1;26539 -1;26594 -1;27410 -1;27440 -1;27500 -1;27600 -1;27552 -1;27607 -1;27680 -1;2\
    7722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04974 R002.0695;16249 R002.0696;16908 R002.0697;17021 R002.0698;18446 R002.0699;18004 R002.070\
    0;18461 R002.0701;21911 R002.0702;22538 R002.0703;18207 R002.0770;22160 R002.0705;19032 R002.0\
    706;22726 R002.0707;25628 R002.0708;25755 R002.0709;25999 R002.0710;26561 R002.0711;22046 R002\
    .0712;22178 R002.0713;24683 R002.0714;25773 R002.0715;22676 R002.0716;22753 R002.0717;26539 R0\
    02.0718;26594 R002.0719;27410 R002.0720;27440 R002.0721;27500 R002.0722;27600 R002.0723;27552 \
    R002.0724;27607 R002.0725;27680 R002.0726;27722 R002.0727"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04968 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2419103) 67108864, degreeTerms% "04968 1;04\
    973 -1;16257 -1;16908 -1;18013 -1;18446 -1;17031 -1;18461 -1;21920 -1;22538 -1;22034 -1;22\
    160 -1;22660 -1;22726 -1;24708 -1;25755 -1;26506 -1;26561 -1;18210 -1;22178 -1;25632 -1;25\
    773 -1;19052 -1;22753 -1;26026 -1;26594 -1;27417 -1;27440 -1;27545 -1;27600 -1;27507 -1;27\
    607 -1;27687 -1;27722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04973 R002.0695;16257 R002.0728;16908 R002.0697;18013 R002.0729;18446 R002.0699;17031 R002.073\
    0;18461 R002.0701;21920 R002.0731;22538 R002.0703;22034 R002.0732;22160 R002.0705;22660 R002.0\
    733;22726 R002.0707;24708 R002.0734;25755 R002.0709;26506 R002.0735;26561 R002.0711;18210 R002\
    .0771;22178 R002.0713;25632 R002.0759;25773 R002.0715;19052 R002.0738;22753 R002.0717;26026 R0\
    02.0739;26594 R002.0719;27417 R002.0760;27440 R002.0721;27545 R002.0741;27600 R002.0723;27507 \
    R002.0742;27607 R002.0725;27687 R002.0743;27722 R002.0727"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04968 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (527231) 33554432, degreeTerms% "04968 1;0497\
    2 -1;16691 -1;17021 -1;18013 -1;18446 -1;21792 -1;21911 -1;21920 -1;22538 -1;18925 -1;1903\
    2 -1;22660 -1;22726 -1;25964 -1;25999 -1;26506 -1;26561 -1;24473 -1;24683 -1;25632 -1;2577\
    3 -1;25981 -1;26539 -1;26026 -1;26594 -1;27461 -1;27500 -1;27545 -1;27600 -1;27631 -1;2768\
    0 -1;27687 -1;27722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04972 R002.0695;16691 R002.0744;17021 R002.0698;18013 R002.0729;18446 R002.0699;21792 R002.074\
    5;21911 R002.0702;21920 R002.0731;22538 R002.0703;18925 R002.0746;19032 R002.0706;22660 R002.0\
    733;22726 R002.0707;25964 R002.0747;25999 R002.0710;26506 R002.0735;26561 R002.0711;24473 R002\
    .0748;24683 R002.0714;25632 R002.0759;25773 R002.0715;25981 R002.0749;26539 R002.0718;26026 R0\
    02.0739;26594 R002.0719;27461 R002.0764;27500 R002.0722;27545 R002.0741;27600 R002.0723;27631 \
    R002.0751;27680 R002.0726;27687 R002.0743;27722 R002.0727"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04968 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-742165) 67108864, degreeTerms% "04968 1;04971 -\
    1;16693 -1;18004 -1;17031 -1;18461 -1;21792 -1;21911 -1;21920 -1;22538 -1;24479 -1;25628 -1;24\
    708 -1;25755 -1;25964 -1;25999 -1;26506 -1;26561 -1;18936 -1;22676 -1;19052 -1;22753 -1;25981 \
    -1;26539 -1;26026 -1;26594 -1;27464 -1;27552 -1;27507 -1;27607 -1;27631 -1;27680 -1;27687 -1;2\
    7722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04971 R002.0695;16693 R002.0752;18004 R002.0700;17031 R002.0730;18461 R002.0701;21792 R002.074\
    5;21911 R002.0702;21920 R002.0731;22538 R002.0703;24479 R002.0753;25628 R002.0708;24708 R002.0\
    734;25755 R002.0709;25964 R002.0747;25999 R002.0710;26506 R002.0735;26561 R002.0711;18936 R002\
    .0754;22676 R002.0716;19052 R002.0738;22753 R002.0717;25981 R002.0749;26539 R002.0718;26026 R0\
    02.0739;26594 R002.0719;27464 R002.0772;27552 R002.0724;27507 R002.0742;27607 R002.0725;27631 \
    R002.0751;27680 R002.0726;27687 R002.0743;27722 R002.0727"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04968 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-20133) 67108864, degreeTerms% "04968 1;0497\
    0 -1;17969 -1;18207 -1;22034 -1;22160 -1;18925 -1;19032 -1;22660 -1;22726 -1;24479 -1;2562\
    8 -1;24708 -1;25755 -1;25964 -1;25999 -1;26506 -1;26561 -1;27394 -1;27410 -1;27417 -1;2744\
    0 -1;27461 -1;27500 -1;27545 -1;27600 -1;27464 -1;27552 -1;27507 -1;27607 -1;27631 -1;2768\
    0 -1;27687 -1;27722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04970 R002.0695;17969 R002.0756;18207 R002.0770;22034 R002.0732;22160 R002.0705;18925 R002.074\
    6;19032 R002.0706;22660 R002.0733;22726 R002.0707;24479 R002.0753;25628 R002.0708;24708 R002.0\
    734;25755 R002.0709;25964 R002.0747;25999 R002.0710;26506 R002.0735;26561 R002.0711;27394 R002\
    .0773;27410 R002.0720;27417 R002.0760;27440 R002.0721;27461 R002.0764;27500 R002.0722;27545 R0\
    02.0741;27600 R002.0723;27464 R002.0772;27552 R002.0724;27507 R002.0742;27607 R002.0725;27631 \
    R002.0751;27680 R002.0726;27687 R002.0743;27722 R002.0727"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04968 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1288643) 67108864, degreeTerms% "04968 1;04\
    969 -1;17963 -1;22046 -1;18210 -1;22178 -1;24473 -1;24683 -1;25632 -1;25773 -1;18936 -1;22\
    676 -1;19052 -1;22753 -1;25981 -1;26539 -1;26026 -1;26594 -1;27394 -1;27410 -1;27417 -1;27\
    440 -1;27461 -1;27500 -1;27545 -1;27600 -1;27464 -1;27552 -1;27507 -1;27607 -1;27631 -1;27\
    680 -1;27687 -1;27722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04969 R002.0695;17963 R002.0762;22046 R002.0712;18210 R002.0771;22178 R002.0713;24473 R002.074\
    8;24683 R002.0714;25632 R002.0759;25773 R002.0715;18936 R002.0754;22676 R002.0716;19052 R002.0\
    738;22753 R002.0717;25981 R002.0749;26539 R002.0718;26026 R002.0739;26594 R002.0719;27394 R002\
    .0773;27410 R002.0720;27417 R002.0760;27440 R002.0721;27461 R002.0764;27500 R002.0722;27545 R0\
    02.0741;27600 R002.0723;27464 R002.0772;27552 R002.0724;27507 R002.0742;27607 R002.0725;27631 \
    R002.0751;27680 R002.0726;27687 R002.0743;27722 R002.0727"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04975 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2286359) 33554432, degreeTerms% "04975 1;04978 \
    -1;16252 -1;16909 -1;17024 -1;18449 -2;18006 -1;21913 -1;22539 -1;18208 -1;22164 -2;19037 -1;2\
    2732 -2;25629 -1;25758 -2;26005 -1;26567 -2;22037 -1;24688 -1;22664 -1;26512 -1;27414 -1;2744\
    1 -1;27502 -1;27602 -2;27547 -1;27682 -1;27723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04978 R002.0763;16252 R002.0696;16909 R002.0697;17024 R002.0698;18449 R002.0699;18006 R002.070\
    0;18449 R002.0701;21913 R002.0702;22539 R002.0703;18208 R002.0704;22164 R002.0705;19037 R002.0\
    706;22732 R002.0707;25629 R002.0708;25758 R002.0709;26005 R002.0710;26567 R002.0711;22037 R002\
    .0712;22164 R002.0713;24688 R002.0714;25758 R002.0715;22664 R002.0716;22732 R002.0717;26512 R0\
    02.0718;26567 R002.0719;27414 R002.0720;27441 R002.0721;27502 R002.0722;27602 R002.0723;27547 \
    R002.0724;27602 R002.0725;27682 R002.0726;27723 R002.0727"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04975 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2286359) 33554432, degreeTerms% "04975 1;0\
    4978 -1;16252 -1;16909 -1;18006 -1;18449 -2;17024 -1;21913 -1;22539 -1;22037 -1;22164 -2;2\
    2664 -1;22732 -2;24688 -1;25758 -2;26512 -1;26567 -2;18208 -1;25629 -1;19037 -1;26005 -1;2\
    7414 -1;27441 -1;27547 -1;27602 -2;27502 -1;27682 -1;27723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04978 R002.0763;16252 R002.0696;16909 R002.0697;17024 R002.0698;18449 R002.0699;18006 R002.070\
    0;18449 R002.0701;21913 R002.0702;22539 R002.0703;18208 R002.0704;22164 R002.0705;19037 R002.0\
    706;22732 R002.0707;25629 R002.0708;25758 R002.0709;26005 R002.0710;26567 R002.0711;22037 R002\
    .0712;22164 R002.0713;24688 R002.0714;25758 R002.0715;22664 R002.0716;22732 R002.0717;26512 R0\
    02.0718;26567 R002.0719;27414 R002.0720;27441 R002.0721;27502 R002.0722;27602 R002.0723;27547 \
    R002.0724;27602 R002.0725;27682 R002.0726;27723 R002.0727"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04975 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1106391) 67108864, degreeTerms% "04975 1;0\
    4977 -1;16692 -1;17024 -1;18006 -1;18449 -1;21793 -1;21913 -2;22539 -1;18928 -1;19037 -1;2\
    2664 -1;22732 -1;25968 -2;26005 -2;26512 -2;26567 -2;24475 -1;24688 -1;25629 -1;25758 -1;2\
    7463 -1;27502 -1;27547 -1;27602 -1;27632 -1;27682 -2;27723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04977 R002.0763;16692 R002.0744;17024 R002.0698;18006 R002.0729;18449 R002.0699;21793 R002.074\
    5;21913 R002.0702;21913 R002.0731;22539 R002.0703;18928 R002.0746;19037 R002.0706;22664 R002.0\
    733;22732 R002.0707;25968 R002.0747;26005 R002.0710;26512 R002.0735;26567 R002.0711;24475 R002\
    .0748;24688 R002.0714;25629 R002.0759;25758 R002.0715;25968 R002.0749;26512 R002.0718;26005 R0\
    02.0739;26567 R002.0719;27463 R002.0764;27502 R002.0722;27547 R002.0741;27602 R002.0723;27632 \
    R002.0751;27682 R002.0726;27682 R002.0743;27723 R002.0727"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04975 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1106391) 67108864, degreeTerms% "04975 1;0\
    4977 -1;16692 -1;18006 -1;17024 -1;18449 -1;21793 -1;21913 -2;22539 -1;24475 -1;25629 -1;2\
    4688 -1;25758 -1;25968 -2;26005 -2;26512 -2;26567 -2;18928 -1;22664 -1;19037 -1;22732 -1;2\
    7463 -1;27547 -1;27502 -1;27602 -1;27632 -1;27682 -2;27723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04977 R002.0763;16692 R002.0744;17024 R002.0698;18006 R002.0729;18449 R002.0699;21793 R002.074\
    5;21913 R002.0702;21913 R002.0731;22539 R002.0703;18928 R002.0746;19037 R002.0706;22664 R002.0\
    733;22732 R002.0707;25968 R002.0747;26005 R002.0710;26512 R002.0735;26567 R002.0711;24475 R002\
    .0748;24688 R002.0714;25629 R002.0759;25758 R002.0715;25968 R002.0749;26512 R002.0718;26005 R0\
    02.0739;26567 R002.0719;27463 R002.0764;27502 R002.0722;27547 R002.0741;27602 R002.0723;27632 \
    R002.0751;27682 R002.0726;27682 R002.0743;27723 R002.0727"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04975 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-343307) 16777216, degreeTerms% "04975 1;04976 \
    -1;17966 -1;18208 -1;22037 -1;22164 -1;18928 -1;19037 -1;22664 -1;22732 -1;24475 -1;25629 -1;2\
    4688 -1;25758 -1;25968 -1;26005 -1;26512 -1;26567 -1;27396 -1;27414 -2;27441 -1;27463 -2;2750\
    2 -2;27547 -2;27602 -2;27632 -1;27682 -2;27723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04976 R002.0763;17966 R002.0774;18208 R002.0704;22037 R002.0732;22164 R002.0705;18928 R002.074\
    6;19037 R002.0706;22664 R002.0733;22732 R002.0707;24475 R002.0753;25629 R002.0708;24688 R002.0\
    734;25758 R002.0709;25968 R002.0747;26005 R002.0710;26512 R002.0735;26567 R002.0711;27396 R002\
    .0775;27414 R002.0720;27414 R002.0740;27441 R002.0721;27463 R002.0764;27502 R002.0722;27547 R0\
    02.0741;27602 R002.0723;27463 R002.0755;27547 R002.0724;27502 R002.0742;27602 R002.0725;27632 \
    R002.0751;27682 R002.0726;27682 R002.0743;27723 R002.0727"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04975 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-343307) 16777216, degreeTerms% "04975 1;04976 \
    -1;17966 -1;22037 -1;18208 -1;22164 -1;24475 -1;24688 -1;25629 -1;25758 -1;18928 -1;22664 -1;1\
    9037 -1;22732 -1;25968 -1;26512 -1;26005 -1;26567 -1;27396 -1;27414 -2;27441 -1;27463 -2;2750\
    2 -2;27547 -2;27602 -2;27632 -1;27682 -2;27723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04976 R002.0763;17966 R002.0774;18208 R002.0704;22037 R002.0732;22164 R002.0705;18928 R002.074\
    6;19037 R002.0706;22664 R002.0733;22732 R002.0707;24475 R002.0753;25629 R002.0708;24688 R002.0\
    734;25758 R002.0709;25968 R002.0747;26005 R002.0710;26512 R002.0735;26567 R002.0711;27396 R002\
    .0775;27414 R002.0720;27414 R002.0740;27441 R002.0721;27463 R002.0764;27502 R002.0722;27547 R0\
    02.0741;27602 R002.0723;27463 R002.0755;27547 R002.0724;27502 R002.0742;27602 R002.0725;27632 \
    R002.0751;27682 R002.0726;27682 R002.0743;27723 R002.0727"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-6863863) 67108864, degreeTerms% "00251 1;0025\
    7 -1;00845 -1;01398 -1;01260 -1;02184 -1;01918 -1;02757 -1;02182 -1;03077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00257 P001.0464;00845 P001.0465;01260 P001.0453;01918 P001.0461;02182 P001.0455;01398 P001.046\
    6;02184 P001.0457;02757 P001.0463;03077 P001.0459"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04640


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-44796961) 67108864, degreeTerms% "00251 1;0025\
    2 -1;01067 -1;01398 -1;01923 -1;02184 -1;02546 -1;02757 -1;02752 -1;03077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00252 P001.0464;01067 P001.0474;01923 P001.0456;01398 P001.0466;02184 P001.0457;02546 P001.047\
    6;02752 P001.0458;02757 P001.0463;03077 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-18139481) 67108864, degreeTerms% "00251 1;0025\
    9 -1;00842 -1;01260 -1;01923 -1;02184 -1;01389 -1;02182 -1;02752 -1;03077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00259 P001.0451;00842 P001.0452;01260 P001.0453;01389 P001.0454;02182 P001.0455;01923 P001.045\
    6;02184 P001.0457;02752 P001.0458;03077 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (6749019) 33554432, degreeTerms% "00251 1;00254 -\
    1;01055 -1;01918 -1;02546 -1;02757 -1;01389 -1;02182 -1;02752 -1;03077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00254 P001.0451;01055 P001.0475;01389 P001.0454;01918 P001.0461;02182 P001.0455;02546 P001.047\
    6;02752 P001.0458;02757 P001.0463;03077 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01053 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1411207) 33554432, degreeTerms% "01053 1;01063 -\
    1;03938 -1;05463 -1;04239 -1;06322 -1;05152 -1;08288 -1;05851 -1;08791 -1;05981 -1;09596 -1;06\
    278 -1;09726 -1;08564 -1;10018 -1;08755 -1;10198 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01063 P001.0608;03938 P001.0625;04239 P001.0610;05152 P001.0626;05851 P001.0612;05981 P001.062\
    7;06278 P001.0614;08564 P001.0628;08755 P001.0616;05463 P001.0629;06322 P001.0618;08288 P001.0\
    630;08791 P001.0620;09596 P002.0642;09726 P001.0622;10018 P001.0632;10198 P001.0624"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01053 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-6097367) 67108864, degreeTerms% "01053 1;01054 \
    -1;04984 -1;05463 -1;06015 -1;06322 -1;07069 -1;08288 -1;08584 -1;08791 -1;09507 -1;09596 -1;0\
    9561 -1;09726 -1;09778 -1;10018 -1;10003 -1;10198 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01054 P001.0608;04984 P001.0639;06015 R002.0766;05463 P001.0629;06322 P001.0618;07069 P001.063\
    5;08584 P001.0619;08288 P001.0630;08791 P001.0620;09507 R001.0451;09561 P001.0621;09596 P002.0\
    642;09726 P001.0622;09778 P001.0636;10003 P001.0623;10018 P001.0632;10198 P001.0624"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01053 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-11384863) 67108864, degreeTerms% "01053 1;0\
    1068 -1;03917 -1;04239 -1;06015 -1;06322 -1;05095 -1;05851 -1;08584 -1;08791 -1;05429 -1;0\
    6278 -1;09561 -1;09726 -1;08268 -1;08755 -1;10003 -1;10198 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01068 P001.0608;03917 P004.1592;04239 P001.0610;05095 P001.0611;05851 P001.0612;05429 P001.061\
    3;06278 P001.0614;08268 P001.0615;08755 P001.0616;06015 R002.0766;06322 P001.0618;08584 P001.0\
    619;08791 P001.0620;09561 P001.0621;09726 P001.0622;10003 P001.0623;10198 P001.0624"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01053 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4367563) 67108864, degreeTerms% "01053 1;01059 \
    -1;04722 -1;05152 -1;07069 -1;08288 -1;05095 -1;05851 -1;08584 -1;08791 -1;07027 -1;08564 -1;0\
    9778 -1;10018 -1;08268 -1;08755 -1;10003 -1;10198 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01059 P001.0608;04722 P001.0633;05095 P001.0611;05152 P001.0626;05851 P001.0612;07027 P001.063\
    4;08268 P001.0615;08564 P001.0628;08755 P001.0616;07069 P001.0635;08584 P001.0619;08288 P001.0\
    630;08791 P001.0620;09778 P001.0636;10003 P001.0623;10018 P001.0632;10198 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01053 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-86811) 1048576, degreeTerms% "01053 1;01056 -1;\
    04951 -1;05981 -1;09507 -1;09596 -1;05429 -1;06278 -1;09561 -1;09726 -1;07027 -1;08564 -1;0977\
    8 -1;10018 -1;08268 -1;08755 -1;10003 -1;10198 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01056 P001.0608;04951 P001.0637;05429 P001.0613;05981 P001.0627;06278 P001.0614;07027 P001.063\
    4;08268 P001.0615;08564 P001.0628;08755 P001.0616;09507 R001.0451;09561 P001.0621;09596 P002.0\
    642;09726 P001.0622;09778 P001.0636;10003 P001.0623;10018 P001.0632;10198 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04979 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (2553307) 67108864, degreeTerms% "04979 1;04985 -\
    1;16253 -1;16910 -1;17023 -1;18451 -1;18007 -1;18463 -1;21914 -1;22542 -1;18209 -1;22162 -1;19\
    035 -1;22729 -1;25631 -1;25761 -1;26004 -1;26568 -1;22044 -1;22173 -1;24687 -1;25776 -1;22673 \
    -1;22747 -1;26540 -1;26595 -1;27413 -1;27442 -1;27503 -1;27603 -1;27553 -1;27608 -1;27683 -1;2\
    7724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04985 R002.0695;16253 R002.0696;16910 R002.0697;17023 R002.0698;18451 R002.0699;18007 R002.070\
    0;18463 R002.0701;21914 R002.0702;22542 R002.0703;18209 R002.0770;22162 R002.0705;19035 R002.0\
    706;22729 R002.0707;25631 R002.0708;25761 R002.0709;26004 R002.0710;26568 R002.0711;22044 R002\
    .0712;22173 R002.0713;24687 R002.0714;25776 R002.0715;22673 R002.0716;22747 R002.0717;26540 R0\
    02.0718;26595 R002.0719;27413 R002.0720;27442 R002.0721;27503 R002.0722;27603 R002.0723;27553 \
    R002.0724;27608 R002.0725;27683 R002.0726;27724 R002.0727"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04979 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-20315) 4194304, degreeTerms% "04979 1;0498\
    4 -1;16258 -1;16910 -1;18014 -1;18451 -1;17030 -1;18463 -1;21921 -1;22542 -1;22036 -1;2216\
    2 -1;22662 -1;22729 -1;24706 -1;25761 -1;26513 -1;26568 -1;18213 -1;22173 -1;25635 -1;2577\
    6 -1;19049 -1;22747 -1;26025 -1;26595 -1;27418 -1;27442 -1;27548 -1;27603 -1;27508 -1;2760\
    8 -1;27688 -1;27724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04984 R002.0695;16258 R002.0728;16910 R002.0697;18014 R002.0729;18451 R002.0699;17030 R002.073\
    0;18463 R002.0701;21921 R002.0731;22542 R002.0703;22036 R002.0732;22162 R002.0705;22662 R002.0\
    733;22729 R002.0707;24706 R002.0734;25761 R002.0709;26513 R002.0735;26568 R002.0711;18213 R002\
    .0771;22173 R002.0713;25635 R002.0759;25776 R002.0715;19049 R002.0738;22747 R002.0717;26025 R0\
    02.0739;26595 R002.0719;27418 R002.0740;27442 R002.0721;27548 R002.0741;27603 R002.0723;27508 \
    R002.0742;27608 R002.0725;27688 R002.0743;27724 R002.0727"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04979 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-252345) 33554432, degreeTerms% "04979 1;04\
    983 -1;16682 -1;17023 -1;18014 -1;18451 -1;21794 -1;21914 -1;21921 -1;22542 -1;18927 -1;19\
    035 -1;22662 -1;22729 -1;25967 -1;26004 -1;26513 -1;26568 -1;24469 -1;24687 -1;25635 -1;25\
    776 -1;25980 -1;26540 -1;26025 -1;26595 -1;27457 -1;27503 -1;27548 -1;27603 -1;27633 -1;27\
    683 -1;27688 -1;27724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04983 R002.0695;16682 R002.0744;17023 R002.0698;18014 R002.0729;18451 R002.0699;21794 R002.074\
    5;21914 R002.0702;21921 R002.0731;22542 R002.0703;18927 R002.0746;19035 R002.0706;22662 R002.0\
    733;22729 R002.0707;25967 R002.0747;26004 R002.0710;26513 R002.0735;26568 R002.0711;24469 R002\
    .0767;24687 R002.0714;25635 R002.0759;25776 R002.0715;25980 R002.0749;26540 R002.0718;26025 R0\
    02.0739;26595 R002.0719;27457 R002.0764;27503 R002.0722;27548 R002.0741;27603 R002.0723;27633 \
    R002.0751;27683 R002.0726;27688 R002.0743;27724 R002.0727"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04979 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1241591) 33554432, degreeTerms% "04979 1;04\
    982 -1;16683 -1;18007 -1;17030 -1;18463 -1;21794 -1;21914 -1;21921 -1;22542 -1;24472 -1;25\
    631 -1;24706 -1;25761 -1;25967 -1;26004 -1;26513 -1;26568 -1;18935 -1;22673 -1;19049 -1;22\
    747 -1;25980 -1;26540 -1;26025 -1;26595 -1;27459 -1;27553 -1;27508 -1;27608 -1;27633 -1;27\
    683 -1;27688 -1;27724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04982 R002.0695;16683 R002.0752;18007 R002.0700;17030 R002.0730;18463 R002.0701;21794 R002.074\
    5;21914 R002.0702;21921 R002.0731;22542 R002.0703;24472 R002.0768;25631 R002.0708;24706 R002.0\
    734;25761 R002.0709;25967 R002.0747;26004 R002.0710;26513 R002.0735;26568 R002.0711;18935 R002\
    .0754;22673 R002.0716;19049 R002.0738;22747 R002.0717;25980 R002.0749;26540 R002.0718;26025 R0\
    02.0739;26595 R002.0719;27459 R002.0755;27553 R002.0724;27508 R002.0742;27608 R002.0725;27633 \
    R002.0751;27683 R002.0726;27688 R002.0743;27724 R002.0727"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04979 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-593039) 33554432, degreeTerms% "04979 1;04\
    981 -1;17972 -1;18209 -1;22036 -1;22162 -1;18927 -1;19035 -1;22662 -1;22729 -1;24472 -1;25\
    631 -1;24706 -1;25761 -1;25967 -1;26004 -1;26513 -1;26568 -1;27397 -1;27413 -1;27418 -1;27\
    442 -1;27457 -1;27503 -1;27548 -1;27603 -1;27459 -1;27553 -1;27508 -1;27608 -1;27633 -1;27\
    683 -1;27688 -1;27724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04981 R002.0695;17972 R002.0756;18209 R002.0770;22036 R002.0732;22162 R002.0705;18927 R002.074\
    6;19035 R002.0706;22662 R002.0733;22729 R002.0707;24472 R002.0768;25631 R002.0708;24706 R002.0\
    734;25761 R002.0709;25967 R002.0747;26004 R002.0710;26513 R002.0735;26568 R002.0711;27397 R002\
    .0769;27413 R002.0720;27418 R002.0740;27442 R002.0721;27457 R002.0764;27503 R002.0722;27548 R0\
    02.0741;27603 R002.0723;27459 R002.0755;27553 R002.0724;27508 R002.0742;27608 R002.0725;27633 \
    R002.0751;27683 R002.0726;27688 R002.0743;27724 R002.0727"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04979 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-4136055) 67108864, degreeTerms% "04979 1;0\
    4980 -1;17967 -1;22044 -1;18213 -1;22173 -1;24469 -1;24687 -1;25635 -1;25776 -1;18935 -1;2\
    2673 -1;19049 -1;22747 -1;25980 -1;26540 -1;26025 -1;26595 -1;27397 -1;27413 -1;27418 -1;2\
    7442 -1;27457 -1;27503 -1;27548 -1;27603 -1;27459 -1;27553 -1;27508 -1;27608 -1;27633 -1;2\
    7683 -1;27688 -1;27724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04980 R002.0695;17967 R002.0762;22044 R002.0712;18213 R002.0771;22173 R002.0713;24469 R002.076\
    7;24687 R002.0714;25635 R002.0759;25776 R002.0715;18935 R002.0754;22673 R002.0716;19049 R002.0\
    738;22747 R002.0717;25980 R002.0749;26540 R002.0718;26025 R002.0739;26595 R002.0719;27397 R002\
    .0769;27413 R002.0720;27418 R002.0740;27442 R002.0721;27457 R002.0764;27503 R002.0722;27548 R0\
    02.0741;27603 R002.0723;27459 R002.0755;27553 R002.0724;27508 R002.0742;27608 R002.0725;27633 \
    R002.0751;27683 R002.0726;27688 R002.0743;27724 R002.0727"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00006 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-7124639) 67108864, degreeTerms% "00006 1;0000\
    7 -1;00031 -1;00084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00007 P001.0441;00031 P001.0442;00084 P001.0443"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-7124639) 67108864, degreeTerms% "00006 1;0000\
    7 -1;00031 -1;00084 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04656


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-670729) 33554432, degreeTerms% "00018 1;00019 -\
    1;00226 -1;00475 -1;00403 -1;00580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00019 P001.0442;00226 P001.0450;00403 P001.0472;00475 P001.0446;00580 P001.0447"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1258231) 16777216, degreeTerms% "00018 1;00022 -\
    1;00168 -1;00475 -1;00280 -1;00580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00022 P001.0442;00168 P001.0444;00280 P001.0445;00475 P001.0446;00580 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4098063) 33554432, degreeTerms% "00018 1;00032 \
    -1;00120 -1;00403 -1;00280 -1;00580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00032 P001.0442;00120 P001.0471;00280 P001.0445;00403 P001.0472;00580 P001.0447"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00165 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (142559) 33554432, degreeTerms% "00165 1;0016\
    6 -1;01008 -1;02519 -1;01283 -1;02627 -2;01836 -1;02032 -1;03024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00166 P001.0451;01008 P001.0460;01283 P001.0454;01836 P002.0640;02032 P001.0455;02519 P001.046\
    2;02627 P001.0458;02627 P001.0463;03024 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00165 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (142559) 33554432, degreeTerms% "00165 1;0016\
    6 -1;01008 -1;02519 -1;01836 -1;02627 -2;01283 -1;02032 -1;03024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00166 P001.0451;01008 P001.0460;01283 P001.0454;01836 P002.0640;02032 P001.0455;02519 P001.046\
    2;02627 P001.0458;02627 P001.0463;03024 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00165 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (27295) 67108864, degreeTerms% "00165 1;00171 -1;\
    00754 -1;01283 -1;01836 -1;02627 -1;01110 -1;02032 -2;03024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00171 P001.0451;00754 P001.0484;01110 P001.0453;01283 P001.0454;02032 P001.0455;01836 P001.060\
    7;02032 P001.0457;02627 P001.0458;03024 P001.0459"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00165 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (27295) 67108864, degreeTerms% "00165 1;00171 -1;\
    00754 -1;01836 -1;01283 -1;02627 -1;01110 -1;02032 -2;03024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00171 P001.0451;00754 P001.0484;01110 P001.0453;01283 P001.0454;02032 P001.0455;01836 P001.060\
    7;02032 P001.0457;02627 P001.0458;03024 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-35305) 33554432, degreeTerms% "00216 1;0022\
    6 -1;00864 -1;01239 -1;01419 -1;02242 -1;01902 -1;02150 -1;02775 -1;03056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00226 P001.0464;00864 P001.0465;01239 P001.0453;01902 P001.0461;02150 P001.0455;01419 P001.046\
    6;02242 P001.0457;02775 P001.0517;03056 P001.0459"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-215893) 67108864, degreeTerms% "00216 1;00236 -\
    1;00805 -1;01239 -1;01960 -1;02242 -1;01373 -1;02150 -1;02718 -1;03056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00236 P001.0464;00805 P001.0452;01239 P001.0453;01373 P001.0454;02150 P001.0455;01960 P001.045\
    6;02242 P001.0457;02718 P001.0458;03056 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4869337) 33554432, degreeTerms% "00216 1;00217 \
    -1;01012 -1;01419 -1;01960 -1;02242 -1;02516 -1;02775 -1;02718 -1;03056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00217 P001.0464;01012 P001.0474;01960 P001.0456;01419 P001.0466;02242 P001.0457;02516 P001.046\
    7;02718 P001.0458;02775 P001.0517;03056 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2340943) 67108864, degreeTerms% "00216 1;0022\
    0 -1;01074 -1;01902 -1;01373 -1;02150 -1;02516 -1;02775 -1;02718 -1;03056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00220 P001.0464;01074 P001.0460;01373 P001.0454;01902 P001.0461;02150 P001.0455;02516 P001.046\
    7;02718 P001.0458;02775 P001.0517;03056 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00998 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1676575) 67108864, degreeTerms% "00998 1;0\
    0999 -1;04989 -1;05482 -1;07042 -1;08317 -1;06054 -1;06385 -1;08618 -1;08889 -1;09493 -1;0\
    9602 -1;09762 -1;10032 -1;09535 -1;09707 -1;09982 -1;10179 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00999 P001.0608;04989 P001.0639;06054 R002.0766;05482 P001.0629;06385 P001.0618;07042 P001.063\
    5;08618 P001.0619;08317 P001.0630;08889 P001.0620;09493 P005.1611;09535 P001.0621;09602 P001.0\
    631;09707 P001.0622;09762 P001.0636;09982 P001.0623;10032 P001.0632;10179 P001.0624"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00998 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-492237) 33554432, degreeTerms% "00998 1;01008 \
    -1;03951 -1;05482 -1;05173 -1;08317 -1;04210 -1;06385 -1;05822 -1;08889 -1;05969 -1;09602 -1;0\
    8539 -1;10032 -1;06257 -1;09707 -1;08713 -1;10179 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01008 P001.0608;03951 P001.0625;04210 P001.0610;05173 P001.0626;05822 P001.0612;05969 P001.062\
    7;06257 P001.0614;08539 P001.0628;08713 P001.0616;05482 P001.0629;06385 P001.0618;08317 P001.0\
    630;08889 P001.0620;09602 P001.0631;09707 P001.0622;10032 P001.0632;10179 P001.0624"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00998 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (181819) 8388608, degreeTerms% "00998 1;0100\
    4 -1;04696 -1;07042 -1;05173 -1;08317 -1;05067 -1;08618 -1;05822 -1;08889 -1;07013 -1;0976\
    2 -1;08539 -1;10032 -1;08228 -1;09982 -1;08713 -1;10179 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01004 P001.0608;04696 P001.0633;05067 P001.0611;05173 P001.0626;05822 P001.0612;07013 P001.063\
    4;08228 P001.0615;08539 P001.0628;08713 P001.0616;07042 P001.0635;08618 P001.0619;08317 P001.0\
    630;08889 P001.0620;09762 P001.0636;09982 P001.0623;10032 P001.0632;10179 P001.0624"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00998 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-656297) 8388608, degreeTerms% "00998 1;01013 -\
    1;03898 -1;06054 -1;04210 -1;06385 -1;05067 -1;08618 -1;05822 -1;08889 -1;05410 -1;09535 -1;06\
    257 -1;09707 -1;08228 -1;09982 -1;08713 -1;10179 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01013 P001.0608;03898 P004.1592;04210 P001.0610;05067 P001.0611;05822 P001.0612;05410 P001.061\
    3;06257 P001.0614;08228 P001.0615;08713 P001.0616;06054 R002.0766;06385 P001.0618;08618 P001.0\
    619;08889 P001.0620;09535 P001.0621;09707 P001.0622;09982 P001.0623;10179 P001.0624"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00998 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-367445) 33554432, degreeTerms% "00998 1;01001 \
    -1;04937 -1;09493 -1;05969 -1;09602 -1;07013 -1;09762 -1;08539 -1;10032 -1;05410 -1;09535 -1;0\
    6257 -1;09707 -1;08228 -1;09982 -1;08713 -1;10179 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01001 P001.0608;04937 P001.0637;05410 P001.0613;05969 P001.0627;06257 P001.0614;07013 P001.063\
    4;08228 P001.0615;08539 P001.0628;08713 P001.0616;09493 P005.1611;09535 P001.0621;09602 P001.0\
    631;09707 P001.0622;09762 P001.0636;09982 P001.0623;10032 P001.0632;10179 P001.0624"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04656
end
end

/- ENReplay.Batches.Degree.B0073 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04672


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04986 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-882669) 67108864, degreeTerms% "04986 1;04989 -\
    1;16259 -1;16911 -1;17028 -1;18466 -2;18016 -1;21923 -1;22546 -1;18214 -1;22171 -2;19047 -1;22\
    744 -2;25639 -1;25782 -2;26024 -1;26596 -2;22043 -1;24705 -1;22671 -1;26541 -1;27417 -1;27443 \
    -1;27509 -1;27609 -2;27554 -1;27689 -1;27725 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04989 R002.0763;16259 R002.0696;16911 R002.0697;17028 R002.0698;18466 R002.0699;18016 R002.070\
    0;18466 R002.0701;21923 R002.0702;22546 R002.0703;18214 R002.0770;22171 R002.0705;19047 R002.0\
    706;22744 R002.0707;25639 R002.0708;25782 R002.0709;26024 R002.0710;26596 R002.0711;22043 R002\
    .0712;22171 R002.0713;24705 R002.0714;25782 R002.0715;22671 R002.0716;22744 R002.0717;26541 R0\
    02.0718;26596 R002.0719;27417 R002.0720;27443 R002.0721;27509 R002.0722;27609 R002.0723;27554 \
    R002.0724;27609 R002.0725;27689 R002.0726;27725 R002.0727"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04986 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-882669) 67108864, degreeTerms% "04986 1;04989 -\
    1;16259 -1;16911 -1;18016 -1;18466 -2;17028 -1;21923 -1;22546 -1;22043 -1;22171 -2;22671 -1;22\
    744 -2;24705 -1;25782 -2;26541 -1;26596 -2;18214 -1;25639 -1;19047 -1;26024 -1;27417 -1;27443 \
    -1;27554 -1;27609 -2;27509 -1;27689 -1;27725 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04989 R002.0763;16259 R002.0696;16911 R002.0697;17028 R002.0698;18466 R002.0699;18016 R002.070\
    0;18466 R002.0701;21923 R002.0702;22546 R002.0703;18214 R002.0770;22171 R002.0705;19047 R002.0\
    706;22744 R002.0707;25639 R002.0708;25782 R002.0709;26024 R002.0710;26596 R002.0711;22043 R002\
    .0712;22171 R002.0713;24705 R002.0714;25782 R002.0715;22671 R002.0716;22744 R002.0717;26541 R0\
    02.0718;26596 R002.0719;27417 R002.0720;27443 R002.0721;27509 R002.0722;27609 R002.0723;27554 \
    R002.0724;27609 R002.0725;27689 R002.0726;27725 R002.0727"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04986 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (276083) 16777216, degreeTerms% "04986 1;0498\
    8 -1;16679 -1;17028 -1;18016 -1;18466 -1;21797 -1;21923 -2;22546 -1;18934 -1;19047 -1;2267\
    1 -1;22744 -1;25978 -2;26024 -2;26541 -2;26596 -2;24467 -1;24705 -1;25639 -1;25782 -1;2745\
    6 -1;27509 -1;27554 -1;27609 -1;27634 -1;27689 -2;27725 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04988 R002.0763;16679 R002.0744;17028 R002.0698;18016 R002.0729;18466 R002.0699;21797 R002.074\
    5;21923 R002.0702;21923 R002.0731;22546 R002.0703;18934 R002.0746;19047 R002.0706;22671 R002.0\
    733;22744 R002.0707;25978 R002.0747;26024 R002.0710;26541 R002.0735;26596 R002.0711;24467 R002\
    .0767;24705 R002.0714;25639 R002.0759;25782 R002.0715;25978 R002.0749;26541 R002.0718;26024 R0\
    02.0739;26596 R002.0719;27456 R002.0764;27509 R002.0722;27554 R002.0741;27609 R002.0723;27634 \
    R002.0751;27689 R002.0726;27689 R002.0743;27725 R002.0727"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04986 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (276083) 16777216, degreeTerms% "04986 1;0498\
    8 -1;16679 -1;18016 -1;17028 -1;18466 -1;21797 -1;21923 -2;22546 -1;24467 -1;25639 -1;2470\
    5 -1;25782 -1;25978 -2;26024 -2;26541 -2;26596 -2;18934 -1;22671 -1;19047 -1;22744 -1;2745\
    6 -1;27554 -1;27509 -1;27609 -1;27634 -1;27689 -2;27725 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04988 R002.0763;16679 R002.0744;17028 R002.0698;18016 R002.0729;18466 R002.0699;21797 R002.074\
    5;21923 R002.0702;21923 R002.0731;22546 R002.0703;18934 R002.0746;19047 R002.0706;22671 R002.0\
    733;22744 R002.0707;25978 R002.0747;26024 R002.0710;26541 R002.0735;26596 R002.0711;24467 R002\
    .0767;24705 R002.0714;25639 R002.0759;25782 R002.0715;25978 R002.0749;26541 R002.0718;26024 R0\
    02.0739;26596 R002.0719;27456 R002.0764;27509 R002.0722;27554 R002.0741;27609 R002.0723;27634 \
    R002.0751;27689 R002.0726;27689 R002.0743;27725 R002.0727"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04986 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-120701) 67108864, degreeTerms% "04986 1;04987 -\
    1;17973 -1;18214 -1;22043 -1;22171 -1;18934 -1;19047 -1;22671 -1;22744 -1;24467 -1;25639 -1;24\
    705 -1;25782 -1;25978 -1;26024 -1;26541 -1;26596 -1;27394 -1;27417 -2;27443 -1;27456 -2;27509 \
    -2;27554 -2;27609 -2;27634 -1;27689 -2;27725 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04987 R002.0763;17973 R002.0774;18214 R002.0770;22043 R002.0732;22171 R002.0705;18934 R002.074\
    6;19047 R002.0706;22671 R002.0733;22744 R002.0707;24467 R002.0768;25639 R002.0708;24705 R002.0\
    734;25782 R002.0709;25978 R002.0747;26024 R002.0710;26541 R002.0735;26596 R002.0711;27394 R002\
    .0776;27417 R002.0720;27417 R002.0740;27443 R002.0721;27456 R002.0764;27509 R002.0722;27554 R0\
    02.0741;27609 R002.0723;27456 R002.0755;27554 R002.0724;27509 R002.0742;27609 R002.0725;27634 \
    R002.0751;27689 R002.0726;27689 R002.0743;27725 R002.0727"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04986 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-120701) 67108864, degreeTerms% "04986 1;04987 -\
    1;17973 -1;22043 -1;18214 -1;22171 -1;24467 -1;24705 -1;25639 -1;25782 -1;18934 -1;22671 -1;19\
    047 -1;22744 -1;25978 -1;26541 -1;26024 -1;26596 -1;27394 -1;27417 -2;27443 -1;27456 -2;27509 \
    -2;27554 -2;27609 -2;27634 -1;27689 -2;27725 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04987 R002.0763;17973 R002.0774;18214 R002.0770;22043 R002.0732;22171 R002.0705;18934 R002.074\
    6;19047 R002.0706;22671 R002.0733;22744 R002.0707;24467 R002.0768;25639 R002.0708;24705 R002.0\
    734;25782 R002.0709;25978 R002.0747;26024 R002.0710;26541 R002.0735;26596 R002.0711;27394 R002\
    .0776;27417 R002.0720;27417 R002.0740;27443 R002.0721;27456 R002.0764;27509 R002.0722;27554 R0\
    02.0741;27609 R002.0723;27456 R002.0755;27554 R002.0724;27509 R002.0742;27609 R002.0725;27634 \
    R002.0751;27689 R002.0726;27689 R002.0743;27725 R002.0727"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00486 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-612589) 33554432, degreeTerms% "00486 1;00488 -\
    1;01290 -1;02564 -1;01707 -1;03107 -2;02637 -1;03230 -1;03611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00488 P002.0762;01290 P002.0708;01707 P002.0709;02564 P002.0697;03107 P002.0699;02637 P002.070\
    5;03230 P002.0707;03107 P002.0701;03611 P002.0703"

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
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00486 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-612589) 33554432, degreeTerms% "00486 1;00488 -\
    1;01290 -1;02564 -1;02637 -1;03107 -2;01707 -1;03230 -1;03611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00488 P002.0762;01290 P002.0708;01707 P002.0709;02564 P002.0697;03107 P002.0699;02637 P002.070\
    5;03230 P002.0707;03107 P002.0701;03611 P002.0703"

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
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00486 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-5721189) 67108864, degreeTerms% "00486 1;00487 \
    -1;01422 -1;01707 -1;02637 -1;03107 -1;02778 -1;03230 -2;03611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00487 P002.0762;01422 P002.0710;01707 P002.0709;02637 P002.0698;03107 P002.0699;02778 P002.070\
    6;03230 P002.0707;03230 P002.0702;03611 P002.0703"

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
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00486 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-5721189) 67108864, degreeTerms% "00486 1;00487 \
    -1;01422 -1;02637 -1;01707 -1;03107 -1;02778 -1;03230 -2;03611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00487 P002.0762;01422 P002.0710;01707 P002.0709;02637 P002.0698;03107 P002.0699;02778 P002.070\
    6;03230 P002.0707;03230 P002.0702;03611 P002.0703"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01278 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (18385) 8388608, degreeTerms% "01278 1;01281 -1;\
    04993 -1;05495 -1;07412 -1;08342 -1;06211 -1;06659 -1;09091 -1;09220 -1;09746 -1;09858 -1;1093\
    2 -1;10998 -1;10278 -1;10477 -1;11199 -1;11424 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01281 P002.0708;04993 P002.0735;05495 P002.0713;06211 P002.0728;06659 P002.0714;07412 P002.073\
    6;08342 P002.0717;09091 P002.0730;09220 P002.0718;09746 P002.0749;09858 P002.0721;10278 P002.0\
    732;10477 P002.0722;10932 P002.0747;10998 P002.0725;11199 P002.0734;11424 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01278 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (194767) 33554432, degreeTerms% "01278 1;01290 -\
    1;04071 -1;05495 -1;05542 -1;08342 -1;04321 -1;06659 -1;06712 -1;09220 -1;07248 -1;09858 -1;09\
    906 -1;10998 -1;07783 -1;10477 -1;10532 -1;11424 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01290 P002.0708;04071 P002.0711;04321 P002.0712;05495 P002.0713;06659 P002.0714;05542 P002.071\
    5;06712 P002.0716;08342 P002.0717;09220 P002.0718;07248 P002.0719;07783 P002.0720;09858 P002.0\
    721;10477 P002.0722;09906 P002.0723;10532 P002.0724;10998 P002.0725;11424 P002.0726"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01278 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1539563) 67108864, degreeTerms% "01278 1;0\
    1280 -1;05015 -1;07412 -1;05542 -1;08342 -1;06258 -1;09091 -1;06712 -1;09220 -1;09760 -1;1\
    0932 -1;09906 -1;10998 -1;10309 -1;11199 -1;10532 -1;11424 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01280 P002.0708;05015 P002.0739;05542 P002.0715;06258 P002.0729;06712 P002.0716;07412 P002.073\
    6;08342 P002.0717;09091 P002.0730;09220 P002.0718;09760 P002.0740;09906 P002.0723;10309 P002.0\
    733;10532 P002.0724;10932 P002.0747;10998 P002.0725;11199 P002.0734;11424 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01278 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1565481) 67108864, degreeTerms% "01278 1;01285 \
    -1;04213 -1;06211 -1;04321 -1;06659 -1;06258 -1;09091 -1;06712 -1;09220 -1;07596 -1;10278 -1;0\
    7783 -1;10477 -1;10309 -1;11199 -1;10532 -1;11424 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01285 P002.0708;04213 P002.0727;04321 P002.0712;06211 P002.0728;06659 P002.0714;06258 P002.072\
    9;06712 P002.0716;09091 P002.0730;09220 P002.0718;07596 P002.0731;07783 P002.0720;10278 P002.0\
    732;10477 P002.0722;10309 P002.0733;10532 P002.0724;11199 P002.0734;11424 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01278 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-6537079) 67108864, degreeTerms% "01278 1;0\
    1279 -1;07039 -1;09746 -1;07248 -1;09858 -1;09760 -1;10932 -1;09906 -1;10998 -1;07596 -1;1\
    0278 -1;07783 -1;10477 -1;10309 -1;11199 -1;10532 -1;11424 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01279 P002.0708;07039 P002.0741;07248 P002.0719;07596 P002.0731;07783 P002.0720;09746 P002.074\
    9;09858 P002.0721;10278 P002.0732;10477 P002.0722;09760 P002.0740;09906 P002.0723;10309 P002.0\
    733;10532 P002.0724;10932 P002.0747;10998 P002.0725;11199 P002.0734;11424 P002.0726"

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
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04990 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1518979) 33554432, degreeTerms% "04990 1;0\
    4993 -1;16260 -1;16912 -1;17056 -1;18467 -2;18019 -1;21927 -1;22547 -1;18277 -1;22226 -2;1\
    9198 -1;22809 -2;25641 -1;25783 -2;26116 -1;26663 -2;22079 -1;24756 -1;22709 -1;26597 -1;2\
    7474 -1;27744 -1;27788 -1;27913 -2;27847 -1;28010 -1;28061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04993 R002.0777;16260 R002.0778;16912 R002.0779;17056 R002.0780;18467 R002.0781;18019 R002.078\
    2;18467 R002.0783;21927 R002.0784;22547 R002.0785;18277 R002.0786;22226 R002.0787;19198 R002.0\
    788;22809 R002.0789;25641 R002.0790;25783 R002.0791;26116 R002.0792;26663 R002.0793;22079 R002\
    .0794;22226 R002.0795;24756 R002.0796;25783 R002.0797;22709 R002.0798;22809 R002.0799;26597 R0\
    02.0800;26663 R002.0801;27474 R002.0802;27744 R002.0803;27788 R002.0804;27913 R002.0805;27847 \
    R002.0806;27913 R002.0807;28010 R002.0808;28061 R002.0809"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04688


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04990 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1518979) 33554432, degreeTerms% "04990 1;04993 \
    -1;16260 -1;16912 -1;18019 -1;18467 -2;17056 -1;21927 -1;22547 -1;22079 -1;22226 -2;22709 -1;2\
    2809 -2;24756 -1;25783 -2;26597 -1;26663 -2;18277 -1;25641 -1;19198 -1;26116 -1;27474 -1;2774\
    4 -1;27847 -1;27913 -2;27788 -1;28010 -1;28061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04993 R002.0777;16260 R002.0778;16912 R002.0779;17056 R002.0780;18467 R002.0781;18019 R002.078\
    2;18467 R002.0783;21927 R002.0784;22547 R002.0785;18277 R002.0786;22226 R002.0787;19198 R002.0\
    788;22809 R002.0789;25641 R002.0790;25783 R002.0791;26116 R002.0792;26663 R002.0793;22079 R002\
    .0794;22226 R002.0795;24756 R002.0796;25783 R002.0797;22709 R002.0798;22809 R002.0799;26597 R0\
    02.0800;26663 R002.0801;27474 R002.0802;27744 R002.0803;27788 R002.0804;27913 R002.0805;27847 \
    R002.0806;27913 R002.0807;28010 R002.0808;28061 R002.0809"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04990 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-328857) 33554432, degreeTerms% "04990 1;04992 -\
    1;16859 -1;17056 -1;18019 -1;18467 -1;21801 -1;21927 -2;22547 -1;19017 -1;19198 -1;22709 -1;22\
    809 -1;26061 -2;26116 -2;26597 -2;26663 -2;24627 -1;24756 -1;25641 -1;25783 -1;27757 -1;27788 \
    -1;27847 -1;27913 -1;27952 -1;28010 -2;28061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04992 R002.0777;16859 R002.0810;17056 R002.0780;18019 R002.0811;18467 R002.0781;21801 R002.081\
    2;21927 R002.0784;21927 R002.0813;22547 R002.0785;19017 R002.0814;19198 R002.0788;22709 R002.0\
    815;22809 R002.0789;26061 R002.0816;26116 R002.0792;26597 R002.0817;26663 R002.0793;24627 R002\
    .0818;24756 R002.0796;25641 R002.0819;25783 R002.0797;26061 R002.0820;26597 R002.0800;26116 R0\
    02.0821;26663 R002.0801;27757 R002.0822;27788 R002.0804;27847 R002.0823;27913 R002.0805;27952 \
    R002.0824;28010 R002.0808;28010 R002.0825;28061 R002.0809"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04990 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-328857) 33554432, degreeTerms% "04990 1;04992 -\
    1;16859 -1;18019 -1;17056 -1;18467 -1;21801 -1;21927 -2;22547 -1;24627 -1;25641 -1;24756 -1;25\
    783 -1;26061 -2;26116 -2;26597 -2;26663 -2;19017 -1;22709 -1;19198 -1;22809 -1;27757 -1;27847 \
    -1;27788 -1;27913 -1;27952 -1;28010 -2;28061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04992 R002.0777;16859 R002.0810;17056 R002.0780;18019 R002.0811;18467 R002.0781;21801 R002.081\
    2;21927 R002.0784;21927 R002.0813;22547 R002.0785;19017 R002.0814;19198 R002.0788;22709 R002.0\
    815;22809 R002.0789;26061 R002.0816;26116 R002.0792;26597 R002.0817;26663 R002.0793;24627 R002\
    .0818;24756 R002.0796;25641 R002.0819;25783 R002.0797;26061 R002.0820;26597 R002.0800;26116 R0\
    02.0821;26663 R002.0801;27757 R002.0822;27788 R002.0804;27847 R002.0823;27913 R002.0805;27952 \
    R002.0824;28010 R002.0808;28010 R002.0825;28061 R002.0809"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04990 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1378003) 67108864, degreeTerms% "04990 1;04991 -\
    1;18055 -1;18277 -1;22079 -1;22226 -1;19017 -1;19198 -1;22709 -1;22809 -1;24627 -1;25641 -1;24\
    756 -1;25783 -1;26061 -1;26116 -1;26597 -1;26663 -1;27444 -1;27474 -2;27744 -1;27757 -2;27788 \
    -2;27847 -2;27913 -2;27952 -1;28010 -2;28061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04991 R002.0777;18055 R002.0826;18277 R002.0786;22079 R002.0827;22226 R002.0787;19017 R002.081\
    4;19198 R002.0788;22709 R002.0815;22809 R002.0789;24627 R002.0828;25641 R002.0790;24756 R002.0\
    829;25783 R002.0791;26061 R002.0816;26116 R002.0792;26597 R002.0817;26663 R002.0793;27444 R002\
    .0830;27474 R002.0802;27474 R002.0831;27744 R002.0803;27757 R002.0822;27788 R002.0804;27847 R0\
    02.0823;27913 R002.0805;27757 R002.0832;27847 R002.0806;27788 R002.0833;27913 R002.0807;27952 \
    R002.0824;28010 R002.0808;28010 R002.0825;28061 R002.0809"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04990 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1378003) 67108864, degreeTerms% "04990 1;04991 -\
    1;18055 -1;22079 -1;18277 -1;22226 -1;24627 -1;24756 -1;25641 -1;25783 -1;19017 -1;22709 -1;19\
    198 -1;22809 -1;26061 -1;26597 -1;26116 -1;26663 -1;27444 -1;27474 -2;27744 -1;27757 -2;27788 \
    -2;27847 -2;27913 -2;27952 -1;28010 -2;28061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04991 R002.0777;18055 R002.0826;18277 R002.0786;22079 R002.0827;22226 R002.0787;19017 R002.081\
    4;19198 R002.0788;22709 R002.0815;22809 R002.0789;24627 R002.0828;25641 R002.0790;24756 R002.0\
    829;25783 R002.0791;26061 R002.0816;26116 R002.0792;26597 R002.0817;26663 R002.0793;27444 R002\
    .0830;27474 R002.0802;27474 R002.0831;27744 R002.0803;27757 R002.0822;27788 R002.0804;27847 R0\
    02.0823;27913 R002.0805;27757 R002.0832;27847 R002.0806;27788 R002.0833;27913 R002.0807;27952 \
    R002.0824;28010 R002.0808;28010 R002.0825;28061 R002.0809"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00503 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-5106997) 67108864, degreeTerms% "00503 1;00510 \
    -1;01306 -1;02584 -1;01723 -1;03144 -1;02582 -1;03160 -1;03142 -1;03624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00510 P002.0695;01306 P002.0708;01723 P002.0709;02582 P002.0697;03142 P002.0699;02584 P002.070\
    5;03144 P002.0707;03160 P002.0701;03624 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00503 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (8553) 16777216, degreeTerms% "00503 1;00504 -1;0\
    1348 -1;02584 -1;02713 -1;03144 -1;01735 -1;03160 -1;03242 -1;03624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00504 P002.0695;01348 P002.0704;02584 P002.0705;02713 P002.0742;03144 P002.0707;01735 P002.070\
    0;03160 P002.0701;03242 P002.0702;03624 P002.0703"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00503 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-915245) 33554432, degreeTerms% "00503 1;00507 -\
    1;01439 -1;01723 -1;02713 -1;03144 -1;02704 -1;03142 -1;03242 -1;03624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00507 P002.0695;01439 P002.0710;01723 P002.0709;02704 P002.0698;03142 P002.0699;02713 P002.074\
    2;03144 P002.0707;03242 P002.0702;03624 P002.0703"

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
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00503 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2035851) 33554432, degreeTerms% "00503 1;00505 \
    -1;01343 -1;02582 -1;01735 -1;03160 -1;02704 -1;03142 -1;03242 -1;03624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00505 P002.0695;01343 P002.0696;02582 P002.0697;02704 P002.0698;03142 P002.0699;01735 P002.070\
    0;03160 P002.0701;03242 P002.0702;03624 P002.0703"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01336 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-72499) 8388608, degreeTerms% "01336 1;01339 -1;\
    05000 -1;05523 -1;07419 -1;08376 -1;06232 -1;06686 -1;09114 -1;09261 -1;09753 -1;09893 -1;1094\
    5 -1;11036 -1;10296 -1;10519 -1;11219 -1;11444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01339 P002.0708;05000 P002.0751;05523 P002.0713;06232 P002.0728;06686 P002.0714;07419 P002.073\
    6;08376 P002.0717;09114 P002.0730;09261 P002.0718;09753 P002.0737;09893 P002.0721;10296 P002.0\
    732;10519 P002.0722;10945 P002.0738;11036 P002.0725;11219 P002.0734;11444 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01336 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-33469) 16777216, degreeTerms% "01336 1;01348 -\
    1;04089 -1;05523 -1;05577 -1;08376 -1;04339 -1;06686 -1;06731 -1;09261 -1;07259 -1;09893 -1;09\
    941 -1;11036 -1;07803 -1;10519 -1;10574 -1;11444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01348 P002.0708;04089 P002.0711;04339 P002.0712;05523 P002.0713;06686 P002.0714;05577 P002.071\
    5;06731 P002.0716;08376 P002.0717;09261 P002.0718;07259 P002.0719;07803 P002.0720;09893 P002.0\
    721;10519 P002.0722;09941 P002.0723;10574 P002.0724;11036 P002.0725;11444 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01336 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (2339269) 67108864, degreeTerms% "01336 1;01338 \
    -1;05040 -1;07419 -1;05577 -1;08376 -1;06286 -1;09114 -1;06731 -1;09261 -1;09787 -1;10945 -1;0\
    9941 -1;11036 -1;10349 -1;11219 -1;10574 -1;11444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01338 P002.0708;05040 P002.0739;05577 P002.0715;06286 P002.0729;06731 P002.0716;07419 P002.073\
    6;08376 P002.0717;09114 P002.0730;09261 P002.0718;09787 P002.0740;09941 P002.0723;10349 P002.0\
    733;10574 P002.0724;10945 P002.0738;11036 P002.0725;11219 P002.0734;11444 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01336 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1105643) 67108864, degreeTerms% "01336 1;01343 \
    -1;04232 -1;06232 -1;04339 -1;06686 -1;06286 -1;09114 -1;06731 -1;09261 -1;07609 -1;10296 -1;0\
    7803 -1;10519 -1;10349 -1;11219 -1;10574 -1;11444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01343 P002.0708;04232 P002.0727;04339 P002.0712;06232 P002.0728;06686 P002.0714;06286 P002.072\
    9;06731 P002.0716;09114 P002.0730;09261 P002.0718;07609 P002.0731;07803 P002.0720;10296 P002.0\
    732;10519 P002.0722;10349 P002.0733;10574 P002.0724;11219 P002.0734;11444 P002.0726"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01336 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-269529) 8388608, degreeTerms% "01336 1;01337 -\
    1;07052 -1;09753 -1;07259 -1;09893 -1;09787 -1;10945 -1;09941 -1;11036 -1;07609 -1;10296 -1;07\
    803 -1;10519 -1;10349 -1;11219 -1;10574 -1;11444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01337 P002.0708;07052 P002.0741;07259 P002.0719;07609 P002.0731;07803 P002.0720;09753 P002.073\
    7;09893 P002.0721;10296 P002.0732;10519 P002.0722;09787 P002.0740;09941 P002.0723;10349 P002.0\
    733;10574 P002.0724;10945 P002.0738;11036 P002.0725;11219 P002.0734;11444 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01296 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2743155) 67108864, degreeTerms% "01296 1;0\
    1306 -1;04076 -1;05502 -1;04327 -1;06672 -1;05500 -1;08348 -1;06670 -1;09226 -1;07253 -1;0\
    9865 -1;07789 -1;10484 -1;09864 -1;11004 -1;10483 -1;11430 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01306 P002.0708;04076 P002.0711;04327 P002.0712;05500 P002.0713;06670 P002.0714;05502 P002.071\
    5;06672 P002.0716;08348 P002.0717;09226 P002.0718;07253 P002.0719;07789 P002.0720;09864 P002.0\
    721;10483 P002.0722;09865 P002.0723;10484 P002.0724;11004 P002.0725;11430 P002.0726"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01296 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-702349) 16777216, degreeTerms% "01296 1;01298 \
    -1;04999 -1;05502 -1;06218 -1;06672 -1;07424 -1;08348 -1;09096 -1;09226 -1;09750 -1;09865 -1;1\
    0284 -1;10484 -1;10935 -1;11004 -1;11205 -1;11430 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01298 P002.0708;04999 P002.0739;05502 P002.0715;06218 P002.0729;06672 P002.0716;07424 P002.073\
    6;08348 P002.0717;09096 P002.0730;09226 P002.0718;09750 P002.0740;09865 P002.0723;10284 P002.0\
    733;10484 P002.0724;10935 P002.0747;11004 P002.0725;11205 P002.0734;11430 P002.0726"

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

end EN.Certificate.ReplayDegreeRows.Rows04688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04704


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01296 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-173191) 4194304, degreeTerms% "01296 1;0130\
    2 -1;04219 -1;04327 -1;06218 -1;06672 -1;06216 -1;06670 -1;09096 -1;09226 -1;07602 -1;0778\
    9 -1;10284 -1;10484 -1;10283 -1;10483 -1;11205 -1;11430 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01302 P002.0708;04219 P002.0727;04327 P002.0712;06216 P002.0728;06670 P002.0714;06218 P002.072\
    9;06672 P002.0716;09096 P002.0730;09226 P002.0718;07602 P002.0731;07789 P002.0720;10283 P002.0\
    744;10483 P002.0722;10284 P002.0733;10484 P002.0724;11205 P002.0734;11430 P002.0726"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01296 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1963793) 33554432, degreeTerms% "01296 1;01299 -\
    1;04997 -1;05500 -1;07424 -1;08348 -1;06216 -1;06670 -1;09096 -1;09226 -1;09749 -1;09864 -1;10\
    935 -1;11004 -1;10283 -1;10483 -1;11205 -1;11430 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01299 P002.0708;04997 P002.0735;05500 P002.0713;06216 P002.0728;06670 P002.0714;07424 P002.073\
    6;08348 P002.0717;09096 P002.0730;09226 P002.0718;09749 P002.0746;09864 P002.0721;10283 P002.0\
    744;10483 P002.0722;10935 P002.0747;11004 P002.0725;11205 P002.0734;11430 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01296 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2198147) 16777216, degreeTerms% "01296 1;01297 \
    -1;07045 -1;07253 -1;09750 -1;09865 -1;07602 -1;07789 -1;10284 -1;10484 -1;09749 -1;09864 -1;1\
    0935 -1;11004 -1;10283 -1;10483 -1;11205 -1;11430 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01297 P002.0708;07045 P002.0741;07253 P002.0719;07602 P002.0731;07789 P002.0720;09749 P002.074\
    6;09864 P002.0721;10283 P002.0744;10483 P002.0722;09750 P002.0740;09865 P002.0723;10284 P002.0\
    733;10484 P002.0724;10935 P002.0747;11004 P002.0725;11205 P002.0734;11430 P002.0726"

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
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04994 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4396135) 67108864, degreeTerms% "04994 1;05\
    000 -1;16261 -1;16913 -1;17057 -1;18469 -1;18020 -1;18471 -1;21928 -1;22549 -1;18278 -1;22\
    228 -1;19200 -1;22811 -1;25642 -1;25785 -1;26117 -1;26664 -1;22082 -1;22230 -1;24759 -1;25\
    788 -1;22712 -1;22813 -1;26604 -1;26670 -1;27475 -1;27745 -1;27789 -1;27914 -1;27850 -1;27\
    916 -1;28011 -1;28062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05000 R002.0834;16261 R002.0778;16913 R002.0779;17057 R002.0780;18469 R002.0781;18020 R002.078\
    2;18471 R002.0783;21928 R002.0784;22549 R002.0785;18278 R002.0835;22228 R002.0787;19200 R002.0\
    788;22811 R002.0789;25642 R002.0790;25785 R002.0791;26117 R002.0792;26664 R002.0793;22082 R002\
    .0794;22230 R002.0795;24759 R002.0796;25788 R002.0797;22712 R002.0798;22813 R002.0799;26604 R0\
    02.0800;26670 R002.0801;27475 R002.0802;27745 R002.0803;27789 R002.0804;27914 R002.0805;27850 \
    R002.0806;27916 R002.0807;28011 R002.0808;28062 R002.0809"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04994 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3553257) 33554432, degreeTerms% "04994 1;04\
    999 -1;16263 -1;16913 -1;18023 -1;18469 -1;17059 -1;18471 -1;21930 -1;22549 -1;22080 -1;22\
    228 -1;22710 -1;22811 -1;24760 -1;25785 -1;26598 -1;26664 -1;18280 -1;22230 -1;25644 -1;25\
    788 -1;19202 -1;22813 -1;26122 -1;26670 -1;27479 -1;27745 -1;27848 -1;27914 -1;27794 -1;27\
    916 -1;28013 -1;28062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04999 R002.0834;16263 R002.0836;16913 R002.0779;18023 R002.0811;18469 R002.0781;17059 R002.083\
    7;18471 R002.0783;21930 R002.0813;22549 R002.0785;22080 R002.0827;22228 R002.0787;22710 R002.0\
    815;22811 R002.0789;24760 R002.0829;25785 R002.0791;26598 R002.0817;26664 R002.0793;18280 R002\
    .0838;22230 R002.0795;25644 R002.0839;25788 R002.0797;19202 R002.0840;22813 R002.0799;26122 R0\
    02.0821;26670 R002.0801;27479 R002.0831;27745 R002.0803;27848 R002.0823;27914 R002.0805;27794 \
    R002.0833;27916 R002.0807;28013 R002.0825;28062 R002.0809"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04994 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-9761961) 67108864, degreeTerms% "04994 1;04\
    998 -1;16860 -1;17057 -1;18023 -1;18469 -1;21802 -1;21928 -1;21930 -1;22549 -1;19018 -1;19\
    200 -1;22710 -1;22811 -1;26062 -1;26117 -1;26598 -1;26664 -1;24629 -1;24759 -1;25644 -1;25\
    788 -1;26067 -1;26604 -1;26122 -1;26670 -1;27758 -1;27789 -1;27848 -1;27914 -1;27953 -1;28\
    011 -1;28013 -1;28062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04998 R002.0834;16860 R002.0810;17057 R002.0780;18023 R002.0811;18469 R002.0781;21802 R002.081\
    2;21928 R002.0784;21930 R002.0813;22549 R002.0785;19018 R002.0814;19200 R002.0788;22710 R002.0\
    815;22811 R002.0789;26062 R002.0816;26117 R002.0792;26598 R002.0817;26664 R002.0793;24629 R002\
    .0818;24759 R002.0796;25644 R002.0839;25788 R002.0797;26067 R002.0820;26604 R002.0800;26122 R0\
    02.0821;26670 R002.0801;27758 R002.0822;27789 R002.0804;27848 R002.0823;27914 R002.0805;27953 \
    R002.0824;28011 R002.0808;28013 R002.0825;28062 R002.0809"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04994 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-9744421) 67108864, degreeTerms% "04994 1;04\
    997 -1;16862 -1;18020 -1;17059 -1;18471 -1;21802 -1;21928 -1;21930 -1;22549 -1;24630 -1;25\
    642 -1;24760 -1;25785 -1;26062 -1;26117 -1;26598 -1;26664 -1;19020 -1;22712 -1;19202 -1;22\
    813 -1;26067 -1;26604 -1;26122 -1;26670 -1;27763 -1;27850 -1;27794 -1;27916 -1;27953 -1;28\
    011 -1;28013 -1;28062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04997 R002.0834;16862 R002.0841;18020 R002.0782;17059 R002.0837;18471 R002.0783;21802 R002.081\
    2;21928 R002.0784;21930 R002.0813;22549 R002.0785;24630 R002.0828;25642 R002.0790;24760 R002.0\
    829;25785 R002.0791;26062 R002.0816;26117 R002.0792;26598 R002.0817;26664 R002.0793;19020 R002\
    .0842;22712 R002.0798;19202 R002.0840;22813 R002.0799;26067 R002.0820;26604 R002.0800;26122 R0\
    02.0821;26670 R002.0801;27763 R002.0832;27850 R002.0806;27794 R002.0833;27916 R002.0807;27953 \
    R002.0824;28011 R002.0808;28013 R002.0825;28062 R002.0809"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04994 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (322939) 16777216, degreeTerms% "04994 1;0499\
    6 -1;18056 -1;18278 -1;22080 -1;22228 -1;19018 -1;19200 -1;22710 -1;22811 -1;24630 -1;2564\
    2 -1;24760 -1;25785 -1;26062 -1;26117 -1;26598 -1;26664 -1;27445 -1;27475 -1;27479 -1;2774\
    5 -1;27758 -1;27789 -1;27848 -1;27914 -1;27763 -1;27850 -1;27794 -1;27916 -1;27953 -1;2801\
    1 -1;28013 -1;28062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04996 R002.0834;18056 R002.0826;18278 R002.0835;22080 R002.0827;22228 R002.0787;19018 R002.081\
    4;19200 R002.0788;22710 R002.0815;22811 R002.0789;24630 R002.0828;25642 R002.0790;24760 R002.0\
    829;25785 R002.0791;26062 R002.0816;26117 R002.0792;26598 R002.0817;26664 R002.0793;27445 R002\
    .0830;27475 R002.0802;27479 R002.0831;27745 R002.0803;27758 R002.0822;27789 R002.0804;27848 R0\
    02.0823;27914 R002.0805;27763 R002.0832;27850 R002.0806;27794 R002.0833;27916 R002.0807;27953 \
    R002.0824;28011 R002.0808;28013 R002.0825;28062 R002.0809"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04994 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1212267) 67108864, degreeTerms% "04994 1;04995 -\
    1;18060 -1;22082 -1;18280 -1;22230 -1;24629 -1;24759 -1;25644 -1;25788 -1;19020 -1;22712 -1;19\
    202 -1;22813 -1;26067 -1;26604 -1;26122 -1;26670 -1;27445 -1;27475 -1;27479 -1;27745 -1;27758 \
    -1;27789 -1;27848 -1;27914 -1;27763 -1;27850 -1;27794 -1;27916 -1;27953 -1;28011 -1;28013 -1;2\
    8062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04995 R002.0834;18060 R002.0843;22082 R002.0794;18280 R002.0838;22230 R002.0795;24629 R002.081\
    8;24759 R002.0796;25644 R002.0839;25788 R002.0797;19020 R002.0842;22712 R002.0798;19202 R002.0\
    840;22813 R002.0799;26067 R002.0820;26604 R002.0800;26122 R002.0821;26670 R002.0801;27445 R002\
    .0830;27475 R002.0802;27479 R002.0831;27745 R002.0803;27758 R002.0822;27789 R002.0804;27848 R0\
    02.0823;27914 R002.0805;27763 R002.0832;27850 R002.0806;27794 R002.0833;27916 R002.0807;27953 \
    R002.0824;28011 R002.0808;28013 R002.0825;28062 R002.0809"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01315 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (31903) 33554432, degreeTerms% "01315 1;01327 -1;\
    04083 -1;05516 -1;04333 -1;06679 -1;05556 -1;08362 -1;06718 -1;09233 -1;07228 -1;09872 -1;0775\
    7 -1;10491 -1;09913 -1;11011 -1;10539 -1;11437 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01327 P002.0708;04083 P002.0711;04333 P002.0712;05516 P002.0713;06679 P002.0714;05556 P002.071\
    5;06718 P002.0716;08362 P002.0717;09233 P002.0718;07228 P002.0719;07757 P002.0720;09872 P002.0\
    721;10491 P002.0722;09913 P002.0723;10539 P002.0724;11011 P002.0725;11437 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01315 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1234905) 33554432, degreeTerms% "01315 1;01318 \
    -1;05006 -1;05516 -1;06225 -1;06679 -1;07437 -1;08362 -1;09102 -1;09233 -1;09750 -1;09872 -1;1\
    0284 -1;10491 -1;10942 -1;11011 -1;11212 -1;11437 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01318 P002.0708;05006 P002.0735;05516 P002.0713;06225 P002.0728;06679 P002.0714;07437 P002.073\
    6;08362 P002.0717;09102 P002.0730;09233 P002.0718;09750 P002.0749;09872 P002.0721;10284 P002.0\
    732;10491 P002.0722;10942 P002.0747;11011 P002.0725;11212 P002.0734;11437 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01315 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (2937743) 67108864, degreeTerms% "01315 1;01322 \
    -1;04226 -1;04333 -1;06225 -1;06679 -1;06265 -1;06718 -1;09102 -1;09233 -1;07572 -1;07757 -1;1\
    0284 -1;10491 -1;10315 -1;10539 -1;11212 -1;11437 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01322 P002.0708;04226 P002.0727;04333 P002.0712;06225 P002.0728;06679 P002.0714;06265 P002.072\
    9;06718 P002.0716;09102 P002.0730;09233 P002.0718;07572 P002.0731;07757 P002.0720;10284 P002.0\
    732;10491 P002.0722;10315 P002.0748;10539 P002.0724;11212 P002.0734;11437 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01315 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (4875339) 67108864, degreeTerms% "01315 1;01317 \
    -1;05022 -1;05556 -1;07437 -1;08362 -1;06265 -1;06718 -1;09102 -1;09233 -1;09766 -1;09913 -1;1\
    0942 -1;11011 -1;10315 -1;10539 -1;11212 -1;11437 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01317 P002.0708;05022 P002.0739;05556 P002.0715;06265 P002.0729;06718 P002.0716;07437 P002.073\
    6;08362 P002.0717;09102 P002.0730;09233 P002.0718;09766 P002.0750;09913 P002.0723;10315 P002.0\
    748;10539 P002.0724;10942 P002.0747;11011 P002.0725;11212 P002.0734;11437 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01315 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1977107) 16777216, degreeTerms% "01315 1;0\
    1316 -1;07019 -1;07228 -1;09750 -1;09872 -1;07572 -1;07757 -1;10284 -1;10491 -1;09766 -1;0\
    9913 -1;10942 -1;11011 -1;10315 -1;10539 -1;11212 -1;11437 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01316 P002.0708;07019 P002.0741;07228 P002.0719;07572 P002.0731;07757 P002.0720;09750 P002.074\
    9;09872 P002.0721;10284 P002.0732;10491 P002.0722;09766 P002.0750;09913 P002.0723;10315 P002.0\
    748;10539 P002.0724;10942 P002.0747;11011 P002.0725;11212 P002.0734;11437 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05001 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-258707) 8388608, degreeTerms% "05001 1;05007 -\
    1;16262 -1;16915 -1;17058 -1;18470 -1;18022 -1;18473 -1;21929 -1;22550 -1;18279 -1;22229 -1;19\
    201 -1;22812 -1;25643 -1;25786 -1;26118 -1;26665 -1;22084 -1;22233 -1;24758 -1;25789 -1;22716 \
    -1;22817 -1;26605 -1;26671 -1;27476 -1;27746 -1;27790 -1;27915 -1;27851 -1;27917 -1;28012 -1;2\
    8063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05007 R002.0834;16262 R002.0778;16915 R002.0779;17058 R002.0780;18470 R002.0781;18022 R002.078\
    2;18473 R002.0783;21929 R002.0784;22550 R002.0785;18279 R002.0786;22229 R002.0787;19201 R002.0\
    788;22812 R002.0789;25643 R002.0790;25786 R002.0791;26118 R002.0792;26665 R002.0793;22084 R002\
    .0794;22233 R002.0795;24758 R002.0796;25789 R002.0797;22716 R002.0798;22817 R002.0799;26605 R0\
    02.0800;26671 R002.0801;27476 R002.0802;27746 R002.0803;27790 R002.0804;27915 R002.0805;27851 \
    R002.0806;27917 R002.0807;28012 R002.0808;28063 R002.0809"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05001 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1021447) 33554432, degreeTerms% "05001 1;0\
    5006 -1;16264 -1;16915 -1;18024 -1;18470 -1;17061 -1;18473 -1;21931 -1;22550 -1;22081 -1;2\
    2229 -1;22711 -1;22812 -1;24763 -1;25786 -1;26599 -1;26665 -1;18280 -1;22233 -1;25644 -1;2\
    5789 -1;19205 -1;22817 -1;26124 -1;26671 -1;27481 -1;27746 -1;27849 -1;27915 -1;27796 -1;2\
    7917 -1;28014 -1;28063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05006 R002.0834;16264 R002.0836;16915 R002.0779;18024 R002.0811;18470 R002.0781;17061 R002.083\
    7;18473 R002.0783;21931 R002.0813;22550 R002.0785;22081 R002.0827;22229 R002.0787;22711 R002.0\
    815;22812 R002.0789;24763 R002.0829;25786 R002.0791;26599 R002.0817;26665 R002.0793;18280 R002\
    .0844;22233 R002.0795;25644 R002.0819;25789 R002.0797;19205 R002.0840;22817 R002.0799;26124 R0\
    02.0821;26671 R002.0801;27481 R002.0831;27746 R002.0803;27849 R002.0823;27915 R002.0805;27796 \
    R002.0833;27917 R002.0807;28014 R002.0825;28063 R002.0809"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04720


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05001 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-7744161) 67108864, degreeTerms% "05001 1;05\
    005 -1;16861 -1;17058 -1;18024 -1;18470 -1;21803 -1;21929 -1;21931 -1;22550 -1;19019 -1;19\
    201 -1;22711 -1;22812 -1;26063 -1;26118 -1;26599 -1;26665 -1;24628 -1;24758 -1;25644 -1;25\
    789 -1;26069 -1;26605 -1;26124 -1;26671 -1;27759 -1;27790 -1;27849 -1;27915 -1;27954 -1;28\
    012 -1;28014 -1;28063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05005 R002.0834;16861 R002.0810;17058 R002.0780;18024 R002.0811;18470 R002.0781;21803 R002.081\
    2;21929 R002.0784;21931 R002.0813;22550 R002.0785;19019 R002.0814;19201 R002.0788;22711 R002.0\
    815;22812 R002.0789;26063 R002.0816;26118 R002.0792;26599 R002.0817;26665 R002.0793;24628 R002\
    .0818;24758 R002.0796;25644 R002.0819;25789 R002.0797;26069 R002.0820;26605 R002.0800;26124 R0\
    02.0821;26671 R002.0801;27759 R002.0822;27790 R002.0804;27849 R002.0823;27915 R002.0805;27954 \
    R002.0824;28012 R002.0808;28014 R002.0825;28063 R002.0809"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05001 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-70889) 4194304, degreeTerms% "05001 1;0500\
    4 -1;16865 -1;18022 -1;17061 -1;18473 -1;21803 -1;21929 -1;21931 -1;22550 -1;24633 -1;2564\
    3 -1;24763 -1;25786 -1;26063 -1;26118 -1;26599 -1;26665 -1;19023 -1;22716 -1;19205 -1;2281\
    7 -1;26069 -1;26605 -1;26124 -1;26671 -1;27765 -1;27851 -1;27796 -1;27917 -1;27954 -1;2801\
    2 -1;28014 -1;28063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05004 R002.0834;16865 R002.0841;18022 R002.0782;17061 R002.0837;18473 R002.0783;21803 R002.081\
    2;21929 R002.0784;21931 R002.0813;22550 R002.0785;24633 R002.0828;25643 R002.0790;24763 R002.0\
    829;25786 R002.0791;26063 R002.0816;26118 R002.0792;26599 R002.0817;26665 R002.0793;19023 R002\
    .0842;22716 R002.0798;19205 R002.0840;22817 R002.0799;26069 R002.0820;26605 R002.0800;26124 R0\
    02.0821;26671 R002.0801;27765 R002.0832;27851 R002.0806;27796 R002.0833;27917 R002.0807;27954 \
    R002.0824;28012 R002.0808;28014 R002.0825;28063 R002.0809"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05001 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-758353) 67108864, degreeTerms% "05001 1;05003 -\
    1;18057 -1;18279 -1;22081 -1;22229 -1;19019 -1;19201 -1;22711 -1;22812 -1;24633 -1;25643 -1;24\
    763 -1;25786 -1;26063 -1;26118 -1;26599 -1;26665 -1;27446 -1;27476 -1;27481 -1;27746 -1;27759 \
    -1;27790 -1;27849 -1;27915 -1;27765 -1;27851 -1;27796 -1;27917 -1;27954 -1;28012 -1;28014 -1;2\
    8063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05003 R002.0834;18057 R002.0826;18279 R002.0786;22081 R002.0827;22229 R002.0787;19019 R002.081\
    4;19201 R002.0788;22711 R002.0815;22812 R002.0789;24633 R002.0828;25643 R002.0790;24763 R002.0\
    829;25786 R002.0791;26063 R002.0816;26118 R002.0792;26599 R002.0817;26665 R002.0793;27446 R002\
    .0830;27476 R002.0802;27481 R002.0831;27746 R002.0803;27759 R002.0822;27790 R002.0804;27849 R0\
    02.0823;27915 R002.0805;27765 R002.0832;27851 R002.0806;27796 R002.0833;27917 R002.0807;27954 \
    R002.0824;28012 R002.0808;28014 R002.0825;28063 R002.0809"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05001 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3722489) 67108864, degreeTerms% "05001 1;05\
    002 -1;18058 -1;22084 -1;18280 -1;22233 -1;24628 -1;24758 -1;25644 -1;25789 -1;19023 -1;22\
    716 -1;19205 -1;22817 -1;26069 -1;26605 -1;26124 -1;26671 -1;27446 -1;27476 -1;27481 -1;27\
    746 -1;27759 -1;27790 -1;27849 -1;27915 -1;27765 -1;27851 -1;27796 -1;27917 -1;27954 -1;28\
    012 -1;28014 -1;28063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05002 R002.0834;18058 R002.0843;22084 R002.0794;18280 R002.0844;22233 R002.0795;24628 R002.081\
    8;24758 R002.0796;25644 R002.0819;25789 R002.0797;19023 R002.0842;22716 R002.0798;19205 R002.0\
    840;22817 R002.0799;26069 R002.0820;26605 R002.0800;26124 R002.0821;26671 R002.0801;27446 R002\
    .0830;27476 R002.0802;27481 R002.0831;27746 R002.0803;27759 R002.0822;27790 R002.0804;27849 R0\
    02.0823;27915 R002.0805;27765 R002.0832;27851 R002.0806;27796 R002.0833;27917 R002.0807;27954 \
    R002.0824;28012 R002.0808;28014 R002.0825;28063 R002.0809"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00519 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1405253) 67108864, degreeTerms% "00519 1;00520 \
    -1;01369 -1;02619 -1;01747 -1;03194 -2;02672 -1;03187 -1;03636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00520 P002.0762;01369 P002.0756;01747 P002.0709;02672 P002.0698;03187 P002.0699;02619 P002.070\
    6;03194 P002.0753;03194 P002.0754;03636 P002.0703"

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
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00519 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1405253) 67108864, degreeTerms% "00519 1;00520 \
    -1;01369 -1;02619 -1;02672 -1;03194 -2;01747 -1;03187 -1;03636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00520 P002.0762;01369 P002.0756;01747 P002.0709;02672 P002.0698;03187 P002.0699;02619 P002.070\
    6;03194 P002.0753;03194 P002.0754;03636 P002.0703"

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
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00519 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-147961) 33554432, degreeTerms% "00519 1;00522 -\
    1;01363 -1;01747 -1;02672 -1;03194 -1;02613 -1;03187 -2;03636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00522 P002.0762;01363 P002.0708;01747 P002.0709;02613 P002.0697;03187 P002.0699;02672 P002.070\
    5;03194 P002.0753;03187 P002.0701;03636 P002.0703"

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
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00519 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-147961) 33554432, degreeTerms% "00519 1;00522 -\
    1;01363 -1;02672 -1;01747 -1;03194 -1;02613 -1;03187 -2;03636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00522 P002.0762;01363 P002.0708;01747 P002.0709;02613 P002.0697;03187 P002.0699;02672 P002.070\
    5;03194 P002.0753;03187 P002.0701;03636 P002.0703"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01357 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-8825361) 67108864, degreeTerms% "01357 1;01360 \
    -1;05011 -1;05537 -1;07431 -1;08390 -1;06246 -1;06700 -1;09121 -1;09268 -1;09757 -1;09900 -1;1\
    0955 -1;11043 -1;10303 -1;10526 -1;11226 -1;11451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01360 P002.0708;05011 P002.0735;05537 P002.0713;06246 P002.0728;06700 P002.0714;07431 P002.073\
    6;08390 P002.0717;09121 P002.0730;09268 P002.0718;09757 P002.0749;09900 P002.0721;10303 P002.0\
    732;10526 P002.0722;10955 P002.0738;11043 P002.0725;11226 P002.0734;11451 P002.0726"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01357 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1782783) 67108864, degreeTerms% "01357 1;01369 \
    -1;04095 -1;05537 -1;05563 -1;08390 -1;04346 -1;06700 -1;06724 -1;09268 -1;07265 -1;09900 -1;0\
    9934 -1;11043 -1;07810 -1;10526 -1;10567 -1;11451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01369 P002.0708;04095 P002.0711;04346 P002.0712;05537 P002.0713;06700 P002.0714;05563 P002.071\
    5;06724 P002.0716;08390 P002.0717;09268 P002.0718;07265 P002.0719;07810 P002.0720;09900 P002.0\
    721;10526 P002.0722;09934 P002.0723;10567 P002.0724;11043 P002.0725;11451 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01357 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-135585) 67108864, degreeTerms% "01357 1;01359 \
    -1;05028 -1;07431 -1;05563 -1;08390 -1;06272 -1;09121 -1;06724 -1;09268 -1;09783 -1;10955 -1;0\
    9934 -1;11043 -1;10342 -1;11226 -1;10567 -1;11451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01359 P002.0708;05028 P002.0739;05563 P002.0715;06272 P002.0729;06724 P002.0716;07431 P002.073\
    6;08390 P002.0717;09121 P002.0730;09268 P002.0718;09783 P002.0740;09934 P002.0723;10342 P002.0\
    733;10567 P002.0724;10955 P002.0738;11043 P002.0725;11226 P002.0734;11451 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01357 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4379879) 33554432, degreeTerms% "01357 1;0\
    1364 -1;04236 -1;06246 -1;04346 -1;06700 -1;06272 -1;09121 -1;06724 -1;09268 -1;07613 -1;1\
    0303 -1;07810 -1;10526 -1;10342 -1;11226 -1;10567 -1;11451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01364 P002.0708;04236 P005.1764;04346 P002.0712;06246 P002.0728;06700 P002.0714;06272 P002.072\
    9;06724 P002.0716;09121 P002.0730;09268 P002.0718;07613 P005.1765;07810 P002.0720;10303 P002.0\
    732;10526 P002.0722;10342 P002.0733;10567 P002.0724;11226 P002.0734;11451 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01357 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2438309) 16777216, degreeTerms% "01357 1;0\
    1358 -1;07059 -1;09757 -1;07265 -1;09900 -1;09783 -1;10955 -1;09934 -1;11043 -1;07613 -1;1\
    0303 -1;07810 -1;10526 -1;10342 -1;11226 -1;10567 -1;11451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01358 P002.0708;07059 P002.0741;07265 P002.0719;07613 P005.1765;07810 P002.0720;09757 P002.074\
    9;09900 P002.0721;10303 P002.0732;10526 P002.0722;09783 P002.0740;09934 P002.0723;10342 P002.0\
    733;10567 P002.0724;10955 P002.0738;11043 P002.0725;11226 P002.0734;11451 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05008 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1447155) 67108864, degreeTerms% "05008 1;0\
    5011 -1;16265 -1;16916 -1;17060 -1;18475 -2;18025 -1;21932 -1;22552 -1;18281 -1;22231 -2;1\
    9204 -1;22815 -2;25646 -1;25792 -2;26123 -1;26672 -2;22083 -1;24762 -1;22714 -1;26606 -1;2\
    7480 -1;27747 -1;27795 -1;27918 -2;27852 -1;28015 -1;28064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05011 R002.0777;16265 R002.0778;16916 R002.0779;17060 R002.0780;18475 R002.0781;18025 R002.078\
    2;18475 R002.0783;21932 R002.0784;22552 R002.0785;18281 R002.0786;22231 R002.0787;19204 R002.0\
    788;22815 R002.0789;25646 R002.0790;25792 R002.0791;26123 R002.0792;26672 R002.0793;22083 R002\
    .0794;22231 R002.0795;24762 R002.0796;25792 R002.0797;22714 R002.0798;22815 R002.0799;26606 R0\
    02.0800;26672 R002.0801;27480 R002.0802;27747 R002.0803;27795 R002.0804;27918 R002.0805;27852 \
    R002.0806;27918 R002.0807;28015 R002.0808;28064 R002.0809"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05008 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1447155) 67108864, degreeTerms% "05008 1;0\
    5011 -1;16265 -1;16916 -1;18025 -1;18475 -2;17060 -1;21932 -1;22552 -1;22083 -1;22231 -2;2\
    2714 -1;22815 -2;24762 -1;25792 -2;26606 -1;26672 -2;18281 -1;25646 -1;19204 -1;26123 -1;2\
    7480 -1;27747 -1;27852 -1;27918 -2;27795 -1;28015 -1;28064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05011 R002.0777;16265 R002.0778;16916 R002.0779;17060 R002.0780;18475 R002.0781;18025 R002.078\
    2;18475 R002.0783;21932 R002.0784;22552 R002.0785;18281 R002.0786;22231 R002.0787;19204 R002.0\
    788;22815 R002.0789;25646 R002.0790;25792 R002.0791;26123 R002.0792;26672 R002.0793;22083 R002\
    .0794;22231 R002.0795;24762 R002.0796;25792 R002.0797;22714 R002.0798;22815 R002.0799;26606 R0\
    02.0800;26672 R002.0801;27480 R002.0802;27747 R002.0803;27795 R002.0804;27918 R002.0805;27852 \
    R002.0806;27918 R002.0807;28015 R002.0808;28064 R002.0809"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05008 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-143789) 1048576, degreeTerms% "05008 1;05010 -\
    1;16863 -1;17060 -1;18025 -1;18475 -1;21804 -1;21932 -2;22552 -1;19022 -1;19204 -1;22714 -1;22\
    815 -1;26068 -2;26123 -2;26606 -2;26672 -2;24632 -1;24762 -1;25646 -1;25792 -1;27764 -1;27795 \
    -1;27852 -1;27918 -1;27955 -1;28015 -2;28064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05010 R002.0777;16863 R002.0810;17060 R002.0780;18025 R002.0811;18475 R002.0781;21804 R002.081\
    2;21932 R002.0784;21932 R002.0813;22552 R002.0785;19022 R002.0814;19204 R002.0788;22714 R002.0\
    815;22815 R002.0789;26068 R002.0816;26123 R002.0792;26606 R002.0817;26672 R002.0793;24632 R002\
    .0818;24762 R002.0796;25646 R002.0819;25792 R002.0797;26068 R002.0820;26606 R002.0800;26123 R0\
    02.0821;26672 R002.0801;27764 R002.0822;27795 R002.0804;27852 R002.0823;27918 R002.0805;27955 \
    R002.0824;28015 R002.0808;28015 R002.0825;28064 R002.0809"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04720
end
end

/- ENReplay.Batches.Degree.B0074 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04736


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05008 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-143789) 1048576, degreeTerms% "05008 1;0501\
    0 -1;16863 -1;18025 -1;17060 -1;18475 -1;21804 -1;21932 -2;22552 -1;24632 -1;25646 -1;2476\
    2 -1;25792 -1;26068 -2;26123 -2;26606 -2;26672 -2;19022 -1;22714 -1;19204 -1;22815 -1;2776\
    4 -1;27852 -1;27795 -1;27918 -1;27955 -1;28015 -2;28064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05010 R002.0777;16863 R002.0810;17060 R002.0780;18025 R002.0811;18475 R002.0781;21804 R002.081\
    2;21932 R002.0784;21932 R002.0813;22552 R002.0785;19022 R002.0814;19204 R002.0788;22714 R002.0\
    815;22815 R002.0789;26068 R002.0816;26123 R002.0792;26606 R002.0817;26672 R002.0793;24632 R002\
    .0818;24762 R002.0796;25646 R002.0819;25792 R002.0797;26068 R002.0820;26606 R002.0800;26123 R0\
    02.0821;26672 R002.0801;27764 R002.0822;27795 R002.0804;27852 R002.0823;27918 R002.0805;27955 \
    R002.0824;28015 R002.0808;28015 R002.0825;28064 R002.0809"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05008 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-5158577) 67108864, degreeTerms% "05008 1;05009 \
    -1;18061 -1;18281 -1;22083 -1;22231 -1;19022 -1;19204 -1;22714 -1;22815 -1;24632 -1;25646 -1;2\
    4762 -1;25792 -1;26068 -1;26123 -1;26606 -1;26672 -1;27448 -1;27480 -2;27747 -1;27764 -2;2779\
    5 -2;27852 -2;27918 -2;27955 -1;28015 -2;28064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05009 R002.0777;18061 R002.0826;18281 R002.0786;22083 R002.0827;22231 R002.0787;19022 R002.081\
    4;19204 R002.0788;22714 R002.0815;22815 R002.0789;24632 R002.0828;25646 R002.0790;24762 R002.0\
    829;25792 R002.0791;26068 R002.0816;26123 R002.0792;26606 R002.0817;26672 R002.0793;27448 R002\
    .0830;27480 R002.0802;27480 R002.0831;27747 R002.0803;27764 R002.0822;27795 R002.0804;27852 R0\
    02.0823;27918 R002.0805;27764 R002.0832;27852 R002.0806;27795 R002.0833;27918 R002.0807;27955 \
    R002.0824;28015 R002.0808;28015 R002.0825;28064 R002.0809"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05008 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-5158577) 67108864, degreeTerms% "05008 1;05009 \
    -1;18061 -1;22083 -1;18281 -1;22231 -1;24632 -1;24762 -1;25646 -1;25792 -1;19022 -1;22714 -1;1\
    9204 -1;22815 -1;26068 -1;26606 -1;26123 -1;26672 -1;27448 -1;27480 -2;27747 -1;27764 -2;2779\
    5 -2;27852 -2;27918 -2;27955 -1;28015 -2;28064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05009 R002.0777;18061 R002.0826;18281 R002.0786;22083 R002.0827;22231 R002.0787;19022 R002.081\
    4;19204 R002.0788;22714 R002.0815;22815 R002.0789;24632 R002.0828;25646 R002.0790;24762 R002.0\
    829;25792 R002.0791;26068 R002.0816;26123 R002.0792;26606 R002.0817;26672 R002.0793;27448 R002\
    .0830;27480 R002.0802;27480 R002.0831;27747 R002.0803;27764 R002.0822;27795 R002.0804;27852 R0\
    02.0823;27918 R002.0805;27764 R002.0832;27852 R002.0806;27795 R002.0833;27918 R002.0807;27955 \
    R002.0824;28015 R002.0808;28015 R002.0825;28064 R002.0809"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00482 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1185859) 67108864, degreeTerms% "00482 1;00484 \
    -1;01289 -1;02639 -1;01706 -1;03231 -1;02562 -1;03102 -1;03105 -1;03610 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00484 P002.0695;01289 P002.0696;02562 P002.0697;02639 P002.0698;03102 P002.0699;01706 P002.076\
    7;03105 P002.0701;03231 P002.0766;03610 P002.0703"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00482 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-945041) 33554432, degreeTerms% "00482 1;00485 -\
    1;01427 -1;02639 -1;02782 -1;03231 -1;01703 -1;03102 -1;03226 -1;03610 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00485 P002.0695;01427 P002.0710;01703 P002.0709;02639 P002.0698;03102 P002.0699;02782 P002.074\
    2;03226 P002.0707;03231 P002.0766;03610 P002.0703"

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
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00482 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-457027) 16777216, degreeTerms% "00482 1;00483 -\
    1;01421 -1;01706 -1;02782 -1;03231 -1;02628 -1;03105 -1;03226 -1;03610 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00483 P002.0695;01421 P002.0704;02628 P002.0705;02782 P002.0742;03226 P002.0707;01706 P002.076\
    7;03105 P002.0701;03231 P002.0766;03610 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00482 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4954785) 67108864, degreeTerms% "00482 1;00487 \
    -1;01285 -1;02562 -1;01703 -1;03102 -1;02628 -1;03105 -1;03226 -1;03610 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00487 P002.0762;01285 P002.0708;01703 P002.0709;02562 P002.0697;03102 P002.0699;02628 P002.070\
    5;03226 P002.0707;03105 P002.0701;03610 P002.0703"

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
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01415 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1236275) 67108864, degreeTerms% "01415 1;01418 \
    -1;05018 -1;05649 -1;07444 -1;08470 -1;06337 -1;06770 -1;09157 -1;09348 -1;09764 -1;10033 -1;1\
    0961 -1;11068 -1;10376 -1;10708 -1;11246 -1;11471 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01418 P002.0708;05018 P002.0751;05649 P002.0713;06337 P002.0728;06770 P002.0714;07444 P002.073\
    6;08470 P002.0717;09157 P002.0730;09348 P002.0718;09764 P002.0737;10033 P002.0721;10376 P002.0\
    732;10708 P002.0722;10961 P002.0738;11068 P002.0725;11246 P002.0734;11471 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01415 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1389563) 67108864, degreeTerms% "01415 1;01427 \
    -1;04119 -1;05649 -1;05682 -1;08470 -1;04363 -1;06770 -1;06795 -1;09348 -1;07277 -1;10033 -1;1\
    0046 -1;11068 -1;07843 -1;10708 -1;10721 -1;11471 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01427 P002.0708;04119 P002.0711;04363 P002.0712;05649 P002.0713;06770 P002.0714;05682 P002.071\
    5;06795 P002.0716;08470 P002.0717;09348 P002.0718;07277 P002.0719;07843 P002.0720;10033 P002.0\
    721;10708 P002.0722;10046 P002.0723;10721 P002.0724;11068 P002.0725;11471 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01415 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1706367) 33554432, degreeTerms% "01415 1;01417 -\
    1;05064 -1;07444 -1;05682 -1;08470 -1;06384 -1;09157 -1;06795 -1;09348 -1;09793 -1;10961 -1;10\
    046 -1;11068 -1;10400 -1;11246 -1;10721 -1;11471 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01417 P002.0708;05064 P002.0739;05682 P002.0715;06384 P002.0729;06795 P002.0716;07444 P002.073\
    6;08470 P002.0717;09157 P002.0730;09348 P002.0718;09793 P002.0750;10046 P002.0723;10400 P002.0\
    748;10721 P002.0724;10961 P002.0738;11068 P002.0725;11246 P002.0734;11471 P002.0726"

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
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01415 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2553981) 67108864, degreeTerms% "01415 1;0\
    1422 -1;04213 -1;06337 -1;04363 -1;06770 -1;06384 -1;09157 -1;06795 -1;09348 -1;07596 -1;1\
    0376 -1;07843 -1;10708 -1;10400 -1;11246 -1;10721 -1;11471 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01422 P002.0708;04213 P002.0760;04363 P002.0712;06337 P002.0728;06770 P002.0714;06384 P002.072\
    9;06795 P002.0716;09157 P002.0730;09348 P002.0718;07596 P002.0764;07843 P002.0720;10376 P002.0\
    732;10708 P002.0722;10400 P002.0748;10721 P002.0724;11246 P002.0734;11471 P002.0726"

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
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01415 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-36025) 33554432, degreeTerms% "01415 1;01416 -\
    1;07073 -1;09764 -1;07277 -1;10033 -1;09793 -1;10961 -1;10046 -1;11068 -1;07596 -1;10376 -1;07\
    843 -1;10708 -1;10400 -1;11246 -1;10721 -1;11471 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01416 P002.0708;07073 P002.0741;07277 P002.0719;07596 P002.0764;07843 P002.0720;09764 P002.073\
    7;10033 P002.0721;10376 P002.0732;10708 P002.0722;09793 P002.0750;10046 P002.0723;10400 P002.0\
    748;10721 P002.0724;10961 P002.0738;11068 P002.0725;11246 P002.0734;11471 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01275 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2051497) 67108864, degreeTerms% "01275 1;0\
    1289 -1;04070 -1;05544 -1;04320 -1;06713 -1;05493 -1;08341 -1;06657 -1;09219 -1;07247 -1;0\
    9907 -1;07782 -1;10533 -1;09857 -1;10997 -1;10476 -1;11423 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01289 P002.0708;04070 P002.0711;04320 R002.0845;05493 P002.0713;06657 P002.0714;05544 P002.071\
    5;06713 R002.0846;08341 P002.0717;09219 P002.0718;07247 P002.0719;07782 P002.0720;09857 P002.0\
    721;10476 P002.0722;09907 P002.0723;10533 P002.0724;10997 P002.0725;11423 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01275 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-581873) 67108864, degreeTerms% "01275 1;01277 \
    -1;05017 -1;05544 -1;06260 -1;06713 -1;07411 -1;08341 -1;09090 -1;09219 -1;09761 -1;09907 -1;1\
    0310 -1;10533 -1;10931 -1;10997 -1;11198 -1;11423 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01277 P002.0708;05017 P002.0739;05544 P002.0715;06260 P002.0729;06713 R002.0846;07411 P002.073\
    6;08341 P002.0717;09090 P002.0730;09219 P002.0718;09761 P002.0740;09907 P002.0723;10310 P002.0\
    733;10533 P002.0724;10931 P002.0747;10997 P002.0725;11198 P002.0734;11423 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01275 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-230997) 16777216, degreeTerms% "01275 1;01284 \
    -1;04212 -1;04320 -1;06260 -1;06713 -1;06209 -1;06657 -1;09090 -1;09219 -1;07595 -1;07782 -1;1\
    0310 -1;10533 -1;10277 -1;10476 -1;11198 -1;11423 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01284 P002.0708;04212 P002.0727;04320 R002.0845;06209 P002.0728;06657 P002.0714;06260 P002.072\
    9;06713 R002.0846;09090 P002.0730;09219 P002.0718;07595 P002.0731;07782 P002.0720;10277 P002.0\
    732;10476 P002.0722;10310 P002.0733;10533 P002.0724;11198 P002.0734;11423 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01275 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (669213) 67108864, degreeTerms% "01275 1;01280 -\
    1;04992 -1;05493 -1;07411 -1;08341 -1;06209 -1;06657 -1;09090 -1;09219 -1;09745 -1;09857 -1;10\
    931 -1;10997 -1;10277 -1;10476 -1;11198 -1;11423 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01280 P002.0708;04992 P002.0735;05493 P002.0713;06209 P002.0728;06657 P002.0714;07411 P002.073\
    6;08341 P002.0717;09090 P002.0730;09219 P002.0718;09745 P002.0749;09857 P002.0721;10277 P002.0\
    732;10476 P002.0722;10931 P002.0747;10997 P002.0725;11198 P002.0734;11423 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04752


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01275 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-653341) 8388608, degreeTerms% "01275 1;0127\
    6 -1;07038 -1;07247 -1;09761 -1;09907 -1;07595 -1;07782 -1;10310 -1;10533 -1;09745 -1;0985\
    7 -1;10931 -1;10997 -1;10277 -1;10476 -1;11198 -1;11423 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01276 P002.0708;07038 P002.0741;07247 P002.0719;07595 P002.0731;07782 P002.0720;09745 P002.074\
    9;09857 P002.0721;10277 P002.0732;10476 P002.0722;09761 P002.0740;09907 P002.0723;10310 P002.0\
    733;10533 P002.0724;10931 P002.0747;10997 P002.0725;11198 P002.0734;11423 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05012 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-309109) 4194304, degreeTerms% "05012 1;0501\
    8 -1;16266 -1;16917 -1;17062 -1;18484 -1;18027 -1;18497 -1;21934 -1;22562 -1;18282 -1;2224\
    3 -1;19207 -1;22819 -1;25647 -1;25802 -1;26125 -1;26673 -1;22097 -1;22256 -1;24780 -1;2582\
    3 -1;22733 -1;22830 -1;26646 -1;26712 -1;27482 -1;27748 -1;27797 -1;27919 -1;27862 -1;2792\
    8 -1;28016 -1;28065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05018 R002.0834;16266 R002.0778;16917 R002.0779;17062 R002.0780;18484 R002.0781;18027 R002.078\
    2;18497 R002.0783;21934 R002.0784;22562 R002.0785;18282 R002.0835;22243 R002.0787;19207 R002.0\
    788;22819 R002.0789;25647 R002.0790;25802 R002.0791;26125 R002.0792;26673 R002.0793;22097 R002\
    .0794;22256 R002.0795;24780 R002.0796;25823 R002.0797;22733 R002.0798;22830 R002.0799;26646 R0\
    02.0800;26712 R002.0801;27482 R002.0802;27748 R002.0803;27797 R002.0804;27919 R002.0805;27862 \
    R002.0806;27928 R002.0807;28016 R002.0808;28065 R002.0809"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05012 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4304557) 67108864, degreeTerms% "05012 1;05\
    017 -1;16276 -1;16917 -1;18045 -1;18484 -1;17073 -1;18497 -1;21947 -1;22562 -1;22086 -1;22\
    243 -1;22718 -1;22819 -1;24786 -1;25802 -1;26607 -1;26673 -1;18292 -1;22256 -1;25659 -1;25\
    823 -1;19216 -1;22830 -1;26155 -1;26712 -1;27504 -1;27748 -1;27853 -1;27919 -1;27809 -1;27\
    928 -1;28025 -1;28065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05017 R002.0834;16276 R002.0836;16917 R002.0779;18045 R002.0811;18484 R002.0781;17073 R002.083\
    7;18497 R002.0783;21947 R002.0813;22562 R002.0785;22086 R002.0827;22243 R002.0787;22718 R002.0\
    815;22819 R002.0789;24786 R002.0829;25802 R002.0791;26607 R002.0817;26673 R002.0793;18292 R002\
    .0838;22256 R002.0795;25659 R002.0839;25823 R002.0797;19216 R002.0840;22830 R002.0799;26155 R0\
    02.0821;26712 R002.0801;27504 R002.0831;27748 R002.0803;27853 R002.0823;27919 R002.0805;27809 \
    R002.0833;27928 R002.0807;28025 R002.0825;28065 R002.0809"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05012 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-917585) 8388608, degreeTerms% "05012 1;0501\
    6 -1;16866 -1;17062 -1;18045 -1;18484 -1;21806 -1;21934 -1;21947 -1;22562 -1;19025 -1;1920\
    7 -1;22718 -1;22819 -1;26070 -1;26125 -1;26607 -1;26673 -1;24641 -1;24780 -1;25659 -1;2582\
    3 -1;26100 -1;26646 -1;26155 -1;26712 -1;27766 -1;27797 -1;27853 -1;27919 -1;27956 -1;2801\
    6 -1;28025 -1;28065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05016 R002.0834;16866 R002.0810;17062 R002.0780;18045 R002.0811;18484 R002.0781;21806 R002.081\
    2;21934 R002.0784;21947 R002.0813;22562 R002.0785;19025 R002.0814;19207 R002.0788;22718 R002.0\
    815;22819 R002.0789;26070 R002.0816;26125 R002.0792;26607 R002.0817;26673 R002.0793;24641 R002\
    .0818;24780 R002.0796;25659 R002.0839;25823 R002.0797;26100 R002.0820;26646 R002.0800;26155 R0\
    02.0821;26712 R002.0801;27766 R002.0822;27797 R002.0804;27853 R002.0823;27919 R002.0805;27956 \
    R002.0824;28016 R002.0808;28025 R002.0825;28065 R002.0809"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05012 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-178649) 4194304, degreeTerms% "05012 1;0501\
    5 -1;16859 -1;18027 -1;17073 -1;18497 -1;21806 -1;21934 -1;21947 -1;22562 -1;24627 -1;2564\
    7 -1;24786 -1;25802 -1;26070 -1;26125 -1;26607 -1;26673 -1;19038 -1;22733 -1;19216 -1;2283\
    0 -1;26100 -1;26646 -1;26155 -1;26712 -1;27778 -1;27862 -1;27809 -1;27928 -1;27956 -1;2801\
    6 -1;28025 -1;28065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05015 R002.0834;16859 R002.0847;18027 R002.0782;17073 R002.0837;18497 R002.0783;21806 R002.081\
    2;21934 R002.0784;21947 R002.0813;22562 R002.0785;24627 R002.0848;25647 R002.0790;24786 R002.0\
    829;25802 R002.0791;26070 R002.0816;26125 R002.0792;26607 R002.0817;26673 R002.0793;19038 R002\
    .0842;22733 R002.0798;19216 R002.0840;22830 R002.0799;26100 R002.0820;26646 R002.0800;26155 R0\
    02.0821;26712 R002.0801;27778 R002.0832;27862 R002.0806;27809 R002.0833;27928 R002.0807;27956 \
    R002.0824;28016 R002.0808;28025 R002.0825;28065 R002.0809"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05012 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1656749) 67108864, degreeTerms% "05012 1;05\
    014 -1;18062 -1;18282 -1;22086 -1;22243 -1;19025 -1;19207 -1;22718 -1;22819 -1;24627 -1;25\
    647 -1;24786 -1;25802 -1;26070 -1;26125 -1;26607 -1;26673 -1;27449 -1;27482 -1;27504 -1;27\
    748 -1;27766 -1;27797 -1;27853 -1;27919 -1;27778 -1;27862 -1;27809 -1;27928 -1;27956 -1;28\
    016 -1;28025 -1;28065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05014 R002.0834;18062 R002.0826;18282 R002.0835;22086 R002.0827;22243 R002.0787;19025 R002.081\
    4;19207 R002.0788;22718 R002.0815;22819 R002.0789;24627 R002.0848;25647 R002.0790;24786 R002.0\
    829;25802 R002.0791;26070 R002.0816;26125 R002.0792;26607 R002.0817;26673 R002.0793;27449 R002\
    .0830;27482 R002.0802;27504 R002.0831;27748 R002.0803;27766 R002.0822;27797 R002.0804;27853 R0\
    02.0823;27919 R002.0805;27778 R002.0832;27862 R002.0806;27809 R002.0833;27928 R002.0807;27956 \
    R002.0824;28016 R002.0808;28025 R002.0825;28065 R002.0809"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05012 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (179255) 4194304, degreeTerms% "05012 1;0501\
    3 -1;18080 -1;22097 -1;18292 -1;22256 -1;24641 -1;24780 -1;25659 -1;25823 -1;19038 -1;2273\
    3 -1;19216 -1;22830 -1;26100 -1;26646 -1;26155 -1;26712 -1;27449 -1;27482 -1;27504 -1;2774\
    8 -1;27766 -1;27797 -1;27853 -1;27919 -1;27778 -1;27862 -1;27809 -1;27928 -1;27956 -1;2801\
    6 -1;28025 -1;28065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05013 R002.0834;18080 R002.0843;22097 R002.0794;18292 R002.0838;22256 R002.0795;24641 R002.081\
    8;24780 R002.0796;25659 R002.0839;25823 R002.0797;19038 R002.0842;22733 R002.0798;19216 R002.0\
    840;22830 R002.0799;26100 R002.0820;26646 R002.0800;26155 R002.0821;26712 R002.0801;27449 R002\
    .0830;27482 R002.0802;27504 R002.0831;27748 R002.0803;27766 R002.0822;27797 R002.0804;27853 R0\
    02.0823;27919 R002.0805;27778 R002.0832;27862 R002.0806;27809 R002.0833;27928 R002.0807;27956 \
    R002.0824;28016 R002.0808;28025 R002.0825;28065 R002.0809"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01312 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (441555) 33554432, degreeTerms% "01312 1;0132\
    6 -1;04082 -1;05558 -1;04332 -1;06719 -1;05514 -1;08361 -1;06677 -1;09232 -1;07227 -1;0991\
    4 -1;07756 -1;10540 -1;09871 -1;11010 -1;10490 -1;11436 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01326 P002.0708;04082 P002.0711;04332 R002.0845;05514 P002.0713;06677 P002.0714;05558 P002.071\
    5;06719 R002.0846;08361 P002.0717;09232 P002.0718;07227 P002.0719;07756 P002.0720;09871 P002.0\
    721;10490 P002.0722;09914 P002.0723;10540 P002.0724;11010 P002.0725;11436 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01312 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1199749) 67108864, degreeTerms% "01312 1;01314 \
    -1;05024 -1;05558 -1;06267 -1;06719 -1;07436 -1;08361 -1;09101 -1;09232 -1;09767 -1;09914 -1;1\
    0316 -1;10540 -1;10941 -1;11010 -1;11211 -1;11436 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01314 P002.0708;05024 P002.0739;05558 P002.0715;06267 P002.0729;06719 R002.0846;07436 P002.073\
    6;08361 P002.0717;09101 P002.0730;09232 P002.0718;09767 P002.0750;09914 P002.0723;10316 P002.0\
    748;10540 P002.0724;10941 P002.0747;11010 P002.0725;11211 P002.0734;11436 P002.0726"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01312 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (16229) 33554432, degreeTerms% "01312 1;01321 -1;\
    04225 -1;04332 -1;06267 -1;06719 -1;06223 -1;06677 -1;09101 -1;09232 -1;07571 -1;07756 -1;1031\
    6 -1;10540 -1;10282 -1;10490 -1;11211 -1;11436 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01321 P002.0708;04225 P002.0727;04332 R002.0845;06223 P002.0728;06677 P002.0714;06267 P002.072\
    9;06719 R002.0846;09101 P002.0730;09232 P002.0718;07571 P002.0731;07756 P002.0720;10282 P002.0\
    732;10490 P002.0722;10316 P002.0748;10540 P002.0724;11211 P002.0734;11436 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01312 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (3593045) 67108864, degreeTerms% "01312 1;01317 \
    -1;05004 -1;05514 -1;07436 -1;08361 -1;06223 -1;06677 -1;09101 -1;09232 -1;09748 -1;09871 -1;1\
    0941 -1;11010 -1;10282 -1;10490 -1;11211 -1;11436 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01317 P002.0708;05004 P002.0735;05514 P002.0713;06223 P002.0728;06677 P002.0714;07436 P002.073\
    6;08361 P002.0717;09101 P002.0730;09232 P002.0718;09748 P002.0749;09871 P002.0721;10282 P002.0\
    732;10490 P002.0722;10941 P002.0747;11010 P002.0725;11211 P002.0734;11436 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01312 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-10657629) 67108864, degreeTerms% "01312 1;\
    01313 -1;07018 -1;07227 -1;09767 -1;09914 -1;07571 -1;07756 -1;10316 -1;10540 -1;09748 -1;\
    09871 -1;10941 -1;11010 -1;10282 -1;10490 -1;11211 -1;11436 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01313 P002.0708;07018 P002.0741;07227 P002.0719;07571 P002.0731;07756 P002.0720;09748 P002.074\
    9;09871 P002.0721;10282 P002.0732;10490 P002.0722;09767 P002.0750;09914 P002.0723;10316 P002.0\
    748;10540 P002.0724;10941 P002.0747;11010 P002.0725;11211 P002.0734;11436 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05019 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (52533) 8388608, degreeTerms% "05019 1;0502\
    5 -1;16267 -1;16919 -1;17064 -1;18485 -1;18029 -1;18499 -1;21936 -1;22563 -1;18284 -1;2224\
    4 -1;19208 -1;22820 -1;25649 -1;25803 -1;26126 -1;26674 -1;22099 -1;22259 -1;24774 -1;2582\
    4 -1;22737 -1;22834 -1;26647 -1;26713 -1;27483 -1;27749 -1;27798 -1;27920 -1;27863 -1;2792\
    9 -1;28017 -1;28066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05025 R002.0834;16267 R002.0778;16919 R002.0779;17064 R002.0780;18485 R002.0781;18029 R002.078\
    2;18499 R002.0783;21936 R002.0784;22563 R002.0785;18284 R002.0835;22244 R002.0787;19208 R002.0\
    788;22820 R002.0789;25649 R002.0790;25803 R002.0791;26126 R002.0792;26674 R002.0793;22099 R002\
    .0794;22259 R002.0795;24774 R002.0796;25824 R002.0797;22737 R002.0798;22834 R002.0799;26647 R0\
    02.0800;26713 R002.0801;27483 R002.0802;27749 R002.0803;27798 R002.0804;27920 R002.0805;27863 \
    R002.0806;27929 R002.0807;28017 R002.0808;28066 R002.0809"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05019 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3870229) 67108864, degreeTerms% "05019 1;0\
    5024 -1;16277 -1;16919 -1;18046 -1;18485 -1;17075 -1;18499 -1;21948 -1;22563 -1;22087 -1;2\
    2244 -1;22719 -1;22820 -1;24789 -1;25803 -1;26608 -1;26674 -1;18294 -1;22259 -1;25660 -1;2\
    5824 -1;19219 -1;22834 -1;26157 -1;26713 -1;27506 -1;27749 -1;27854 -1;27920 -1;27810 -1;2\
    7929 -1;28026 -1;28066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05024 R002.0834;16277 R002.0836;16919 R002.0779;18046 R002.0811;18485 R002.0781;17075 R002.083\
    7;18499 R002.0783;21948 R002.0813;22563 R002.0785;22087 R002.0827;22244 R002.0787;22719 R002.0\
    815;22820 R002.0789;24789 R002.0829;25803 R002.0791;26608 R002.0817;26674 R002.0793;18294 R002\
    .0838;22259 R002.0795;25660 R002.0819;25824 R002.0797;19219 R002.0840;22834 R002.0799;26157 R0\
    02.0821;26713 R002.0801;27506 R002.0831;27749 R002.0803;27854 R002.0823;27920 R002.0805;27810 \
    R002.0849;27929 R002.0807;28026 R002.0825;28066 R002.0809"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05019 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-11817939) 67108864, degreeTerms% "05019 1;\
    05023 -1;16867 -1;17064 -1;18046 -1;18485 -1;21807 -1;21936 -1;21948 -1;22563 -1;19026 -1;\
    19208 -1;22719 -1;22820 -1;26071 -1;26126 -1;26608 -1;26674 -1;24636 -1;24774 -1;25660 -1;\
    25824 -1;26102 -1;26647 -1;26157 -1;26713 -1;27767 -1;27798 -1;27854 -1;27920 -1;27957 -1;\
    28017 -1;28026 -1;28066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05023 R002.0834;16867 R002.0810;17064 R002.0780;18046 R002.0811;18485 R002.0781;21807 R002.081\
    2;21936 R002.0784;21948 R002.0813;22563 R002.0785;19026 R002.0814;19208 R002.0788;22719 R002.0\
    815;22820 R002.0789;26071 R002.0816;26126 R002.0792;26608 R002.0817;26674 R002.0793;24636 R002\
    .0818;24774 R002.0796;25660 R002.0819;25824 R002.0797;26102 R002.0820;26647 R002.0800;26157 R0\
    02.0821;26713 R002.0801;27767 R002.0822;27798 R002.0804;27854 R002.0823;27920 R002.0805;27957 \
    R002.0824;28017 R002.0808;28026 R002.0825;28066 R002.0809"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05019 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-891927) 16777216, degreeTerms% "05019 1;05\
    022 -1;16865 -1;18029 -1;17075 -1;18499 -1;21807 -1;21936 -1;21948 -1;22563 -1;24633 -1;25\
    649 -1;24789 -1;25803 -1;26071 -1;26126 -1;26608 -1;26674 -1;19041 -1;22737 -1;19219 -1;22\
    834 -1;26102 -1;26647 -1;26157 -1;26713 -1;27779 -1;27863 -1;27810 -1;27929 -1;27957 -1;28\
    017 -1;28026 -1;28066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05022 R002.0834;16865 R002.0847;18029 R002.0782;17075 R002.0837;18499 R002.0783;21807 R002.081\
    2;21936 R002.0784;21948 R002.0813;22563 R002.0785;24633 R002.0848;25649 R002.0790;24789 R002.0\
    829;25803 R002.0791;26071 R002.0816;26126 R002.0792;26608 R002.0817;26674 R002.0793;19041 R002\
    .0842;22737 R002.0798;19219 R002.0840;22834 R002.0799;26102 R002.0820;26647 R002.0800;26157 R0\
    02.0821;26713 R002.0801;27779 R002.0850;27863 R002.0806;27810 R002.0849;27929 R002.0807;27957 \
    R002.0824;28017 R002.0808;28026 R002.0825;28066 R002.0809"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04768


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05019 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1793983) 67108864, degreeTerms% "05019 1;05\
    021 -1;18063 -1;18284 -1;22087 -1;22244 -1;19026 -1;19208 -1;22719 -1;22820 -1;24633 -1;25\
    649 -1;24789 -1;25803 -1;26071 -1;26126 -1;26608 -1;26674 -1;27450 -1;27483 -1;27506 -1;27\
    749 -1;27767 -1;27798 -1;27854 -1;27920 -1;27779 -1;27863 -1;27810 -1;27929 -1;27957 -1;28\
    017 -1;28026 -1;28066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05021 R002.0834;18063 R002.0826;18284 R002.0835;22087 R002.0827;22244 R002.0787;19026 R002.081\
    4;19208 R002.0788;22719 R002.0815;22820 R002.0789;24633 R002.0848;25649 R002.0790;24789 R002.0\
    829;25803 R002.0791;26071 R002.0816;26126 R002.0792;26608 R002.0817;26674 R002.0793;27450 R002\
    .0830;27483 R002.0802;27506 R002.0831;27749 R002.0803;27767 R002.0822;27798 R002.0804;27854 R0\
    02.0823;27920 R002.0805;27779 R002.0850;27863 R002.0806;27810 R002.0849;27929 R002.0807;27957 \
    R002.0824;28017 R002.0808;28026 R002.0825;28066 R002.0809"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05019 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (266385) 67108864, degreeTerms% "05019 1;0502\
    0 -1;18075 -1;22099 -1;18294 -1;22259 -1;24636 -1;24774 -1;25660 -1;25824 -1;19041 -1;2273\
    7 -1;19219 -1;22834 -1;26102 -1;26647 -1;26157 -1;26713 -1;27450 -1;27483 -1;27506 -1;2774\
    9 -1;27767 -1;27798 -1;27854 -1;27920 -1;27779 -1;27863 -1;27810 -1;27929 -1;27957 -1;2801\
    7 -1;28026 -1;28066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05020 R002.0834;18075 R002.0843;22099 R002.0794;18294 R002.0838;22259 R002.0795;24636 R002.081\
    8;24774 R002.0796;25660 R002.0819;25824 R002.0797;19041 R002.0842;22737 R002.0798;19219 R002.0\
    840;22834 R002.0799;26102 R002.0820;26647 R002.0800;26157 R002.0821;26713 R002.0801;27450 R002\
    .0830;27483 R002.0802;27506 R002.0831;27749 R002.0803;27767 R002.0822;27798 R002.0804;27854 R0\
    02.0823;27920 R002.0805;27779 R002.0850;27863 R002.0806;27810 R002.0849;27929 R002.0807;27957 \
    R002.0824;28017 R002.0808;28026 R002.0825;28066 R002.0809"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00521 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2666491) 67108864, degreeTerms% "00521 1;00523 \
    -1;01368 -1;02674 -1;01748 -1;03189 -2;02617 -1;03192 -1;03637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00523 R000.0000;01368 P002.0756;01748 P002.0709;02674 P002.0755;03189 P002.0699;02617 P002.074\
    2;03192 P002.0753;03189 P002.0754;03637 P002.0703"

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
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00521 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2666491) 67108864, degreeTerms% "00521 1;00523 \
    -1;01368 -1;02674 -1;02617 -1;03189 -2;01748 -1;03192 -1;03637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00523 R000.0000;01368 P002.0756;01748 P002.0709;02674 P002.0755;03189 P002.0699;02617 P002.074\
    2;03192 P002.0753;03189 P002.0754;03637 P002.0703"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00521 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-488143) 67108864, degreeTerms% "00521 1;00522 -\
    1;01364 -1;01748 -1;02617 -1;03189 -1;02668 -1;03192 -2;03637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00522 R000.0000;01364 P002.0708;01748 P002.0709;02617 P002.0697;03189 P002.0699;02668 P002.070\
    5;03192 P002.0753;03192 P002.0701;03637 P002.0703"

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
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00521 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-488143) 67108864, degreeTerms% "00521 1;00522 -\
    1;01364 -1;02617 -1;01748 -1;03189 -1;02668 -1;03192 -2;03637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00522 R000.0000;01364 P002.0708;01748 P002.0709;02617 P002.0697;03189 P002.0699;02668 P002.070\
    5;03192 P002.0753;03192 P002.0701;03637 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01354 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-661897) 16777216, degreeTerms% "01354 1;01356 -\
    1;05029 -1;05565 -1;07430 -1;08389 -1;06274 -1;06726 -1;09120 -1;09267 -1;09784 -1;09935 -1;10\
    954 -1;11042 -1;10343 -1;10568 -1;11225 -1;11450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01356 P002.0708;05029 P002.0739;05565 P002.0715;06274 P002.0729;06726 P002.0716;07430 P002.073\
    6;08389 P002.0717;09120 P002.0730;09267 P002.0718;09784 P002.0740;09935 P002.0723;10343 P002.0\
    733;10568 P002.0724;10954 P002.0738;11042 P002.0725;11225 P002.0734;11450 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01354 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1061219) 16777216, degreeTerms% "01354 1;01368 \
    -1;04094 -1;05565 -1;05535 -1;08389 -1;04345 -1;06726 -1;06698 -1;09267 -1;07264 -1;09935 -1;0\
    9899 -1;11042 -1;07809 -1;10568 -1;10525 -1;11450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01368 P002.0708;04094 P002.0711;04345 P002.0712;05535 P002.0713;06698 P002.0714;05565 P002.071\
    5;06726 P002.0716;08389 P002.0717;09267 P002.0718;07264 P002.0719;07809 P002.0720;09899 P002.0\
    721;10525 P002.0722;09935 P002.0723;10568 P002.0724;11042 P002.0725;11450 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01354 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (2093769) 33554432, degreeTerms% "01354 1;01359 -\
    1;05010 -1;07430 -1;05535 -1;08389 -1;06244 -1;09120 -1;06698 -1;09267 -1;09755 -1;10954 -1;09\
    899 -1;11042 -1;10301 -1;11225 -1;10525 -1;11450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01359 P002.0708;05010 P002.0735;05535 P002.0713;06244 P002.0728;06698 P002.0714;07430 P002.073\
    6;08389 P002.0717;09120 P002.0730;09267 P002.0718;09755 P002.0749;09899 P002.0721;10301 P002.0\
    732;10525 P002.0722;10954 P002.0738;11042 P002.0725;11225 P002.0734;11450 P002.0726"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01354 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-715285) 8388608, degreeTerms% "01354 1;0136\
    3 -1;04236 -1;06274 -1;04345 -1;06726 -1;06244 -1;09120 -1;06698 -1;09267 -1;07613 -1;1034\
    3 -1;07809 -1;10568 -1;10301 -1;11225 -1;10525 -1;11450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01363 P002.0708;04236 P002.0727;04345 P002.0712;06244 P002.0728;06698 P002.0714;06274 P002.072\
    9;06726 P002.0716;09120 P002.0730;09267 P002.0718;07613 P002.0731;07809 P002.0720;10301 P002.0\
    732;10525 P002.0722;10343 P002.0733;10568 P002.0724;11225 P002.0734;11450 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01354 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4597743) 67108864, degreeTerms% "01354 1;0\
    1355 -1;07058 -1;09784 -1;07264 -1;09935 -1;09755 -1;10954 -1;09899 -1;11042 -1;07613 -1;1\
    0343 -1;07809 -1;10568 -1;10301 -1;11225 -1;10525 -1;11450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01355 P002.0708;07058 P002.0741;07264 P002.0719;07613 P002.0731;07809 P002.0720;09755 P002.074\
    9;09899 P002.0721;10301 P002.0732;10525 P002.0722;09784 P002.0740;09935 P002.0723;10343 P002.0\
    733;10568 P002.0724;10954 P002.0738;11042 P002.0725;11225 P002.0734;11450 P002.0726"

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
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05026 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-257461) 4194304, degreeTerms% "05026 1;05029 -\
    1;16268 -1;16920 -1;17065 -1;18486 -2;18030 -1;21937 -1;22564 -1;18287 -1;22245 -2;19209 -1;22\
    821 -2;25651 -1;25805 -2;26130 -1;26679 -2;22088 -1;24781 -1;22720 -1;26613 -1;27486 -1;27750 \
    -1;27801 -1;27921 -2;27855 -1;28018 -1;28067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05029 R002.0777;16268 R002.0778;16920 R002.0779;17065 R002.0780;18486 R002.0781;18030 R002.078\
    2;18486 R002.0783;21937 R002.0784;22564 R002.0785;18287 R002.0835;22245 R002.0787;19209 R002.0\
    788;22821 R002.0789;25651 R002.0790;25805 R002.0791;26130 R002.0792;26679 R002.0793;22088 R002\
    .0794;22245 R002.0795;24781 R002.0796;25805 R002.0797;22720 R002.0798;22821 R002.0799;26613 R0\
    02.0800;26679 R002.0801;27486 R002.0802;27750 R002.0803;27801 R002.0804;27921 R002.0805;27855 \
    R002.0806;27921 R002.0807;28018 R002.0808;28067 R002.0809"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05026 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-257461) 4194304, degreeTerms% "05026 1;05029 -\
    1;16268 -1;16920 -1;18030 -1;18486 -2;17065 -1;21937 -1;22564 -1;22088 -1;22245 -2;22720 -1;22\
    821 -2;24781 -1;25805 -2;26613 -1;26679 -2;18287 -1;25651 -1;19209 -1;26130 -1;27486 -1;27750 \
    -1;27855 -1;27921 -2;27801 -1;28018 -1;28067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05029 R002.0777;16268 R002.0778;16920 R002.0779;17065 R002.0780;18486 R002.0781;18030 R002.078\
    2;18486 R002.0783;21937 R002.0784;22564 R002.0785;18287 R002.0835;22245 R002.0787;19209 R002.0\
    788;22821 R002.0789;25651 R002.0790;25805 R002.0791;26130 R002.0792;26679 R002.0793;22088 R002\
    .0794;22245 R002.0795;24781 R002.0796;25805 R002.0797;22720 R002.0798;22821 R002.0799;26613 R0\
    02.0800;26679 R002.0801;27486 R002.0802;27750 R002.0803;27801 R002.0804;27921 R002.0805;27855 \
    R002.0806;27921 R002.0807;28018 R002.0808;28067 R002.0809"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05026 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1209921) 16777216, degreeTerms% "05026 1;0\
    5028 -1;16863 -1;17065 -1;18030 -1;18486 -1;21808 -1;21937 -2;22564 -1;19027 -1;19209 -1;2\
    2720 -1;22821 -1;26075 -2;26130 -2;26613 -2;26679 -2;24632 -1;24781 -1;25651 -1;25805 -1;2\
    7770 -1;27801 -1;27855 -1;27921 -1;27958 -1;28018 -2;28067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05028 R002.0777;16863 R002.0851;17065 R002.0780;18030 R002.0811;18486 R002.0781;21808 R002.081\
    2;21937 R002.0784;21937 R002.0813;22564 R002.0785;19027 R002.0814;19209 R002.0788;22720 R002.0\
    815;22821 R002.0789;26075 R002.0816;26130 R002.0792;26613 R002.0817;26679 R002.0793;24632 R002\
    .0852;24781 R002.0796;25651 R002.0819;25805 R002.0797;26075 R002.0820;26613 R002.0800;26130 R0\
    02.0821;26679 R002.0801;27770 R002.0822;27801 R002.0804;27855 R002.0823;27921 R002.0805;27958 \
    R002.0824;28018 R002.0808;28018 R002.0825;28067 R002.0809"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05026 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1209921) 16777216, degreeTerms% "05026 1;0\
    5028 -1;16863 -1;18030 -1;17065 -1;18486 -1;21808 -1;21937 -2;22564 -1;24632 -1;25651 -1;2\
    4781 -1;25805 -1;26075 -2;26130 -2;26613 -2;26679 -2;19027 -1;22720 -1;19209 -1;22821 -1;2\
    7770 -1;27855 -1;27801 -1;27921 -1;27958 -1;28018 -2;28067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05028 R002.0777;16863 R002.0851;17065 R002.0780;18030 R002.0811;18486 R002.0781;21808 R002.081\
    2;21937 R002.0784;21937 R002.0813;22564 R002.0785;19027 R002.0814;19209 R002.0788;22720 R002.0\
    815;22821 R002.0789;26075 R002.0816;26130 R002.0792;26613 R002.0817;26679 R002.0793;24632 R002\
    .0852;24781 R002.0796;25651 R002.0819;25805 R002.0797;26075 R002.0820;26613 R002.0800;26130 R0\
    02.0821;26679 R002.0801;27770 R002.0822;27801 R002.0804;27855 R002.0823;27921 R002.0805;27958 \
    R002.0824;28018 R002.0808;28018 R002.0825;28067 R002.0809"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05026 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1425341) 16777216, degreeTerms% "05026 1;05027 \
    -1;18066 -1;18287 -1;22088 -1;22245 -1;19027 -1;19209 -1;22720 -1;22821 -1;24632 -1;25651 -1;2\
    4781 -1;25805 -1;26075 -1;26130 -1;26613 -1;26679 -1;27453 -1;27486 -2;27750 -1;27770 -2;2780\
    1 -2;27855 -2;27921 -2;27958 -1;28018 -2;28067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05027 R002.0777;18066 R002.0826;18287 R002.0835;22088 R002.0827;22245 R002.0787;19027 R002.081\
    4;19209 R002.0788;22720 R002.0815;22821 R002.0789;24632 R002.0848;25651 R002.0790;24781 R002.0\
    829;25805 R002.0791;26075 R002.0816;26130 R002.0792;26613 R002.0817;26679 R002.0793;27453 R002\
    .0830;27486 R002.0802;27486 R002.0831;27750 R002.0803;27770 R002.0822;27801 R002.0804;27855 R0\
    02.0823;27921 R002.0805;27770 R002.0832;27855 R002.0806;27801 R002.0833;27921 R002.0807;27958 \
    R002.0824;28018 R002.0808;28018 R002.0825;28067 R002.0809"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04784


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05026 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1425341) 16777216, degreeTerms% "05026 1;05027 -\
    1;18066 -1;22088 -1;18287 -1;22245 -1;24632 -1;24781 -1;25651 -1;25805 -1;19027 -1;22720 -1;19\
    209 -1;22821 -1;26075 -1;26613 -1;26130 -1;26679 -1;27453 -1;27486 -2;27750 -1;27770 -2;27801 \
    -2;27855 -2;27921 -2;27958 -1;28018 -2;28067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05027 R002.0777;18066 R002.0826;18287 R002.0835;22088 R002.0827;22245 R002.0787;19027 R002.081\
    4;19209 R002.0788;22720 R002.0815;22821 R002.0789;24632 R002.0848;25651 R002.0790;24781 R002.0\
    829;25805 R002.0791;26075 R002.0816;26130 R002.0792;26613 R002.0817;26679 R002.0793;27453 R002\
    .0830;27486 R002.0802;27486 R002.0831;27750 R002.0803;27770 R002.0822;27801 R002.0804;27855 R0\
    02.0823;27921 R002.0805;27770 R002.0832;27855 R002.0806;27801 R002.0833;27921 R002.0807;27958 \
    R002.0824;28018 R002.0808;28018 R002.0825;28067 R002.0809"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01394 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (3624627) 67108864, degreeTerms% "01394 1;01397 -\
    1;05036 -1;05628 -1;07468 -1;08436 -1;06309 -1;06751 -1;09138 -1;09294 -1;09773 -1;09970 -1;10\
    970 -1;11061 -1;10329 -1;10610 -1;11239 -1;11464 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01397 P002.0708;05036 P002.0751;05628 P002.0713;06309 P002.0728;06751 P002.0714;07468 P002.073\
    6;08436 P002.0717;09138 P002.0730;09294 P002.0718;09773 P002.0749;09970 P002.0721;10329 P002.0\
    732;10610 P002.0722;10970 P002.0747;11061 P002.0725;11239 P002.0734;11464 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01394 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-218591) 33554432, degreeTerms% "01394 1;01406 -\
    1;04113 -1;05628 -1;05640 -1;08436 -1;04357 -1;06751 -1;06756 -1;09294 -1;07235 -1;09970 -1;09\
    976 -1;11061 -1;07770 -1;10610 -1;10616 -1;11464 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01406 P002.0708;04113 P002.0711;04357 P002.0712;05628 P002.0713;06751 P002.0714;05640 P002.071\
    5;06756 P002.0716;08436 P002.0717;09294 P002.0718;07235 P002.0719;07770 P002.0720;09970 P002.0\
    721;10610 P002.0722;09976 P002.0723;10616 P002.0724;11061 P002.0725;11464 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01394 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (6912497) 67108864, degreeTerms% "01394 1;01396 -\
    1;05058 -1;07468 -1;05640 -1;08436 -1;06321 -1;09138 -1;06756 -1;09294 -1;09775 -1;10970 -1;09\
    976 -1;11061 -1;10334 -1;11239 -1;10616 -1;11464 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01396 P002.0708;05058 P002.0739;05640 P002.0715;06321 P002.0729;06756 P002.0716;07468 P002.073\
    6;08436 P002.0717;09138 P002.0730;09294 P002.0718;09775 P002.0750;09976 P002.0723;10334 P002.0\
    748;10616 P002.0724;10970 P002.0747;11061 P002.0725;11239 P002.0734;11464 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01394 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1756787) 33554432, degreeTerms% "01394 1;01401 -\
    1;04242 -1;06309 -1;04357 -1;06751 -1;06321 -1;09138 -1;06756 -1;09294 -1;07583 -1;10329 -1;07\
    770 -1;10610 -1;10334 -1;11239 -1;10616 -1;11464 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01401 P002.0708;04242 P002.0760;04357 P002.0712;06309 P002.0728;06751 P002.0714;06321 P002.072\
    9;06756 P002.0716;09138 P002.0730;09294 P002.0718;07583 P002.0731;07770 P002.0720;10329 P002.0\
    732;10610 P002.0722;10334 P002.0748;10616 P002.0724;11239 P002.0734;11464 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01394 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (4363801) 67108864, degreeTerms% "01394 1;01395 -\
    1;07026 -1;09773 -1;07235 -1;09970 -1;09775 -1;10970 -1;09976 -1;11061 -1;07583 -1;10329 -1;07\
    770 -1;10610 -1;10334 -1;11239 -1;10616 -1;11464 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01395 P002.0708;07026 P002.0741;07235 P002.0719;07583 P002.0731;07770 P002.0720;09773 P002.074\
    9;09970 P002.0721;10329 P002.0732;10610 P002.0722;09775 P002.0750;09976 P002.0723;10334 P002.0\
    748;10616 P002.0724;10970 P002.0747;11061 P002.0725;11239 P002.0734;11464 P002.0726"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05030 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-230723) 33554432, degreeTerms% "05030 1;05036 -\
    1;16269 -1;16922 -1;17068 -1;18488 -1;18031 -1;18492 -1;21938 -1;22565 -1;18285 -1;22248 -1;19\
    211 -1;22824 -1;25650 -1;25806 -1;26132 -1;26680 -1;22093 -1;22251 -1;24784 -1;25812 -1;22727 \
    -1;22826 -1;26621 -1;26687 -1;27488 -1;27751 -1;27803 -1;27922 -1;27859 -1;27925 -1;28019 -1;2\
    8068 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05036 R002.0834;16269 R002.0778;16922 R002.0779;17068 R002.0780;18488 R002.0781;18031 R002.078\
    2;18492 R002.0783;21938 R002.0784;22565 R002.0785;18285 R002.0835;22248 R002.0787;19211 R002.0\
    788;22824 R002.0789;25650 R002.0790;25806 R002.0791;26132 R002.0792;26680 R002.0793;22093 R002\
    .0794;22251 R002.0795;24784 R002.0796;25812 R002.0797;22727 R002.0798;22826 R002.0799;26621 R0\
    02.0800;26687 R002.0801;27488 R002.0802;27751 R002.0803;27803 R002.0804;27922 R002.0805;27859 \
    R002.0806;27925 R002.0807;28019 R002.0808;28068 R002.0809"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05030 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-7922469) 67108864, degreeTerms% "05030 1;05\
    035 -1;16273 -1;16922 -1;18041 -1;18488 -1;17070 -1;18492 -1;21943 -1;22565 -1;22090 -1;22\
    248 -1;22724 -1;22824 -1;24775 -1;25806 -1;26614 -1;26680 -1;18290 -1;22251 -1;25656 -1;25\
    812 -1;19213 -1;22826 -1;26137 -1;26687 -1;27492 -1;27751 -1;27856 -1;27922 -1;27806 -1;27\
    925 -1;28022 -1;28068 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05035 R002.0834;16273 R002.0836;16922 R002.0779;18041 R002.0811;18488 R002.0781;17070 R002.083\
    7;18492 R002.0783;21943 R002.0813;22565 R002.0785;22090 R002.0827;22248 R002.0787;22724 R002.0\
    815;22824 R002.0789;24775 R002.0829;25806 R002.0791;26614 R002.0817;26680 R002.0793;18290 R002\
    .0838;22251 R002.0795;25656 R002.0839;25812 R002.0797;19213 R002.0840;22826 R002.0799;26137 R0\
    02.0821;26687 R002.0801;27492 R002.0831;27751 R002.0803;27856 R002.0823;27922 R002.0805;27806 \
    R002.0833;27925 R002.0807;28022 R002.0825;28068 R002.0809"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05030 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-5957555) 67108864, degreeTerms% "05030 1;05\
    034 -1;16870 -1;17068 -1;18041 -1;18488 -1;21809 -1;21938 -1;21943 -1;22565 -1;19030 -1;19\
    211 -1;22724 -1;22824 -1;26077 -1;26132 -1;26614 -1;26680 -1;24643 -1;24784 -1;25656 -1;25\
    812 -1;26082 -1;26621 -1;26137 -1;26687 -1;27772 -1;27803 -1;27856 -1;27922 -1;27959 -1;28\
    019 -1;28022 -1;28068 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05034 R002.0834;16870 R002.0810;17068 R002.0780;18041 R002.0811;18488 R002.0781;21809 R002.081\
    2;21938 R002.0784;21943 R002.0813;22565 R002.0785;19030 R002.0814;19211 R002.0788;22724 R002.0\
    815;22824 R002.0789;26077 R002.0816;26132 R002.0792;26614 R002.0817;26680 R002.0793;24643 R002\
    .0818;24784 R002.0796;25656 R002.0839;25812 R002.0797;26082 R002.0820;26621 R002.0800;26137 R0\
    02.0821;26687 R002.0801;27772 R002.0822;27803 R002.0804;27856 R002.0823;27922 R002.0805;27959 \
    R002.0824;28019 R002.0808;28022 R002.0825;28068 R002.0809"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05030 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-301611) 2097152, degreeTerms% "05030 1;0503\
    3 -1;16864 -1;18031 -1;17070 -1;18492 -1;21809 -1;21938 -1;21943 -1;22565 -1;24631 -1;2565\
    0 -1;24775 -1;25806 -1;26077 -1;26132 -1;26614 -1;26680 -1;19033 -1;22727 -1;19213 -1;2282\
    6 -1;26082 -1;26621 -1;26137 -1;26687 -1;27775 -1;27859 -1;27806 -1;27925 -1;27959 -1;2801\
    9 -1;28022 -1;28068 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05033 R002.0834;16864 R002.0847;18031 R002.0782;17070 R002.0837;18492 R002.0783;21809 R002.081\
    2;21938 R002.0784;21943 R002.0813;22565 R002.0785;24631 R002.0848;25650 R002.0790;24775 R002.0\
    829;25806 R002.0791;26077 R002.0816;26132 R002.0792;26614 R002.0817;26680 R002.0793;19033 R002\
    .0842;22727 R002.0798;19213 R002.0840;22826 R002.0799;26082 R002.0820;26621 R002.0800;26137 R0\
    02.0821;26687 R002.0801;27775 R002.0832;27859 R002.0806;27806 R002.0833;27925 R002.0807;27959 \
    R002.0824;28019 R002.0808;28022 R002.0825;28068 R002.0809"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05030 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-492087) 67108864, degreeTerms% "05030 1;05\
    032 -1;18064 -1;18285 -1;22090 -1;22248 -1;19030 -1;19211 -1;22724 -1;22824 -1;24631 -1;25\
    650 -1;24775 -1;25806 -1;26077 -1;26132 -1;26614 -1;26680 -1;27455 -1;27488 -1;27492 -1;27\
    751 -1;27772 -1;27803 -1;27856 -1;27922 -1;27775 -1;27859 -1;27806 -1;27925 -1;27959 -1;28\
    019 -1;28022 -1;28068 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05032 R002.0834;18064 R002.0826;18285 R002.0835;22090 R002.0827;22248 R002.0787;19030 R002.081\
    4;19211 R002.0788;22724 R002.0815;22824 R002.0789;24631 R002.0848;25650 R002.0790;24775 R002.0\
    829;25806 R002.0791;26077 R002.0816;26132 R002.0792;26614 R002.0817;26680 R002.0793;27455 R002\
    .0830;27488 R002.0802;27492 R002.0831;27751 R002.0803;27772 R002.0822;27803 R002.0804;27856 R0\
    02.0823;27922 R002.0805;27775 R002.0832;27859 R002.0806;27806 R002.0833;27925 R002.0807;27959 \
    R002.0824;28019 R002.0808;28022 R002.0825;28068 R002.0809"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05030 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (61567) 67108864, degreeTerms% "05030 1;0503\
    1 -1;18071 -1;22093 -1;18290 -1;22251 -1;24643 -1;24784 -1;25656 -1;25812 -1;19033 -1;2272\
    7 -1;19213 -1;22826 -1;26082 -1;26621 -1;26137 -1;26687 -1;27455 -1;27488 -1;27492 -1;2775\
    1 -1;27772 -1;27803 -1;27856 -1;27922 -1;27775 -1;27859 -1;27806 -1;27925 -1;27959 -1;2801\
    9 -1;28022 -1;28068 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05031 R002.0834;18071 R002.0843;22093 R002.0794;18290 R002.0838;22251 R002.0795;24643 R002.081\
    8;24784 R002.0796;25656 R002.0839;25812 R002.0797;19033 R002.0842;22727 R002.0798;19213 R002.0\
    840;22826 R002.0799;26082 R002.0820;26621 R002.0800;26137 R002.0821;26687 R002.0801;27455 R002\
    .0830;27488 R002.0802;27492 R002.0831;27751 R002.0803;27772 R002.0822;27803 R002.0804;27856 R0\
    02.0823;27922 R002.0805;27775 R002.0832;27859 R002.0806;27806 R002.0833;27925 R002.0807;27959 \
    R002.0824;28019 R002.0808;28022 R002.0825;28068 R002.0809"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00496 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-458191) 67108864, degreeTerms% "00496 1;00497 \
    -1;01347 -1;02715 -1;01734 -1;03243 -1;02578 -1;03139 -1;03158 -1;03621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00497 P002.0695;01347 P002.0704;02578 P002.0705;02715 P002.0742;03139 P002.0707;01734 P002.076\
    7;03158 P002.0701;03243 P002.0766;03621 P002.0703"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00496 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-585527) 16777216, degreeTerms% "00496 1;00500 \
    -1;01443 -1;02715 -1;02709 -1;03243 -1;01719 -1;03139 -1;03137 -1;03621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00500 P002.0695;01443 P002.0710;01719 P002.0709;02709 P002.0698;03137 P002.0699;02715 P002.074\
    2;03139 P002.0707;03243 P002.0766;03621 P002.0703"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00496 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2212567) 67108864, degreeTerms% "00496 1;0049\
    8 -1;01342 -1;01734 -1;02709 -1;03243 -1;02573 -1;03158 -1;03137 -1;03621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00498 P002.0695;01342 P002.0696;02573 P002.0697;02709 P002.0698;03137 P002.0699;01734 P002.076\
    7;03158 P002.0701;03243 P002.0766;03621 P002.0703"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00496 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-4853495) 67108864, degreeTerms% "00496 1;0050\
    7 -1;01302 -1;02578 -1;01719 -1;03139 -1;02573 -1;03158 -1;03137 -1;03621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00507 P002.0695;01302 P002.0708;01719 P002.0709;02573 P002.0697;03137 P002.0699;02578 P002.070\
    5;03139 P002.0707;03158 P002.0701;03621 P002.0703"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04784
end
end

/- ENReplay.Batches.Degree.B0075 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04800


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01433 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1142661) 33554432, degreeTerms% "01433 1;01435 \
    -1;05043 -1;05663 -1;07456 -1;08476 -1;06351 -1;06783 -1;09163 -1;09354 -1;09791 -1;10040 -1;1\
    0966 -1;11073 -1;10383 -1;10715 -1;11252 -1;11477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01435 P002.0708;05043 P005.1766;05663 P002.0715;06351 P002.0729;06783 P002.0716;07456 P002.073\
    6;08476 P002.0717;09163 P002.0730;09354 P002.0718;09791 P002.0759;10040 P002.0723;10383 P002.0\
    748;10715 P002.0724;10966 P002.0738;11073 P002.0725;11252 P002.0734;11477 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01433 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-922645) 33554432, degreeTerms% "01433 1;01443 -\
    1;04124 -1;05663 -1;05661 -1;08476 -1;04369 -1;06783 -1;06781 -1;09354 -1;07282 -1;10040 -1;10\
    039 -1;11073 -1;07849 -1;10715 -1;10714 -1;11477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01443 P002.0708;04124 P002.0711;04369 P002.0712;05661 P002.0713;06781 P002.0714;05663 P002.071\
    5;06783 P002.0716;08476 P002.0717;09354 P002.0718;07282 P002.0719;07849 P002.0720;10039 P002.0\
    721;10714 P002.0722;10040 P002.0723;10715 P002.0724;11073 P002.0725;11477 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01433 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (690535) 16777216, degreeTerms% "01433 1;0143\
    6 -1;05041 -1;07456 -1;05661 -1;08476 -1;06349 -1;09163 -1;06781 -1;09354 -1;09789 -1;1096\
    6 -1;10039 -1;11073 -1;10381 -1;11252 -1;10714 -1;11477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01436 P002.0708;05041 P002.0751;05661 P002.0713;06349 P002.0728;06781 P002.0714;07456 P002.073\
    6;08476 P002.0717;09163 P002.0730;09354 P002.0718;09789 P002.0737;10039 P002.0721;10381 P002.0\
    732;10714 P002.0722;10966 P002.0738;11073 P002.0725;11252 P002.0734;11477 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01433 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3523989) 33554432, degreeTerms% "01433 1;01439 \
    -1;04219 -1;06351 -1;04369 -1;06783 -1;06349 -1;09163 -1;06781 -1;09354 -1;07602 -1;10383 -1;0\
    7849 -1;10715 -1;10381 -1;11252 -1;10714 -1;11477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01439 P002.0708;04219 P002.0760;04369 P002.0712;06349 P002.0728;06781 P002.0714;06351 P002.072\
    9;06783 P002.0716;09163 P002.0730;09354 P002.0718;07602 P002.0764;07849 P002.0720;10381 P002.0\
    732;10714 P002.0722;10383 P002.0748;10715 P002.0724;11252 P002.0734;11477 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01433 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-81303) 67108864, degreeTerms% "01433 1;0143\
    4 -1;07079 -1;09791 -1;07282 -1;10040 -1;09789 -1;10966 -1;10039 -1;11073 -1;07602 -1;1038\
    3 -1;07849 -1;10715 -1;10381 -1;11252 -1;10714 -1;11477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01434 P002.0708;07079 P002.0741;07282 P002.0719;07602 P002.0764;07849 P002.0720;09789 P002.073\
    7;10039 P002.0721;10381 P002.0732;10714 P002.0722;09791 P002.0759;10040 P002.0723;10383 P002.0\
    748;10715 P002.0724;10966 P002.0738;11073 P002.0725;11252 P002.0734;11477 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01333 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1743537) 67108864, degreeTerms% "01333 1;01347 -\
    1;04088 -1;05579 -1;04338 -1;06732 -1;05521 -1;08375 -1;06684 -1;09260 -1;07258 -1;09942 -1;07\
    802 -1;10575 -1;09892 -1;11035 -1;10518 -1;11443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01347 P002.0708;04088 P002.0711;04338 R002.0845;05521 P002.0713;06684 P002.0714;05579 P002.071\
    5;06732 R002.0846;08375 P002.0717;09260 P002.0718;07258 P002.0719;07802 P002.0720;09892 P002.0\
    721;10518 P002.0722;09942 P002.0723;10575 P002.0724;11035 P002.0725;11443 P002.0726"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01333 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (675127) 67108864, degreeTerms% "01333 1;0133\
    5 -1;05042 -1;05579 -1;06288 -1;06732 -1;07418 -1;08375 -1;09113 -1;09260 -1;09788 -1;0994\
    2 -1;10350 -1;10575 -1;10944 -1;11035 -1;11218 -1;11443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01335 P002.0708;05042 P002.0739;05579 P002.0715;06288 P002.0729;06732 R002.0846;07418 P002.073\
    6;08375 P002.0717;09113 P002.0730;09260 P002.0718;09788 P002.0740;09942 P002.0723;10350 P002.0\
    733;10575 P002.0724;10944 P002.0738;11035 P002.0725;11218 P002.0734;11443 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01333 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2558149) 33554432, degreeTerms% "01333 1;01342 \
    -1;04231 -1;04338 -1;06288 -1;06732 -1;06230 -1;06684 -1;09113 -1;09260 -1;07608 -1;07802 -1;1\
    0350 -1;10575 -1;10294 -1;10518 -1;11218 -1;11443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01342 P002.0708;04231 P002.0727;04338 R002.0845;06230 P002.0728;06684 P002.0714;06288 P002.072\
    9;06732 R002.0846;09113 P002.0730;09260 P002.0718;07608 P002.0731;07802 P002.0720;10294 P002.0\
    732;10518 P002.0722;10350 P002.0733;10575 P002.0724;11218 P002.0734;11443 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01333 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (214277) 67108864, degreeTerms% "01333 1;0133\
    8 -1;04998 -1;05521 -1;07418 -1;08375 -1;06230 -1;06684 -1;09113 -1;09260 -1;09751 -1;0989\
    2 -1;10944 -1;11035 -1;10294 -1;10518 -1;11218 -1;11443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01338 P002.0708;04998 P002.0751;05521 P002.0713;06230 P002.0728;06684 P002.0714;07418 P002.073\
    6;08375 P002.0717;09113 P002.0730;09260 P002.0718;09751 P002.0737;09892 P002.0721;10294 P002.0\
    732;10518 P002.0722;10944 P002.0738;11035 P002.0725;11218 P002.0734;11443 P002.0726"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01333 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-711465) 8388608, degreeTerms% "01333 1;0133\
    4 -1;07051 -1;07258 -1;09788 -1;09942 -1;07608 -1;07802 -1;10350 -1;10575 -1;09751 -1;0989\
    2 -1;10944 -1;11035 -1;10294 -1;10518 -1;11218 -1;11443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01334 P002.0708;07051 P002.0741;07258 P002.0719;07608 P002.0731;07802 P002.0720;09751 P002.073\
    7;09892 P002.0721;10294 P002.0732;10518 P002.0722;09788 P002.0740;09942 P002.0723;10350 P002.0\
    733;10575 P002.0724;10944 P002.0738;11035 P002.0725;11218 P002.0734;11443 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05037 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-392695) 33554432, degreeTerms% "05037 1;05\
    043 -1;16270 -1;16923 -1;17066 -1;18490 -1;18032 -1;18501 -1;21939 -1;22568 -1;18288 -1;22\
    246 -1;19210 -1;22822 -1;25653 -1;25809 -1;26131 -1;26681 -1;22098 -1;22257 -1;24783 -1;25\
    827 -1;22735 -1;22832 -1;26648 -1;26714 -1;27487 -1;27752 -1;27802 -1;27923 -1;27864 -1;27\
    930 -1;28020 -1;28069 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05043 R002.0834;16270 R002.0778;16923 R002.0779;17066 R002.0780;18490 R002.0781;18032 R002.078\
    2;18501 R002.0783;21939 R002.0784;22568 R002.0785;18288 R002.0835;22246 R002.0787;19210 R002.0\
    788;22822 R002.0789;25653 R002.0790;25809 R002.0791;26131 R002.0792;26681 R002.0793;22098 R002\
    .0794;22257 R002.0795;24783 R002.0796;25827 R002.0797;22735 R002.0798;22832 R002.0799;26648 R0\
    02.0800;26714 R002.0801;27487 R002.0802;27752 R002.0803;27802 R002.0804;27923 R002.0805;27864 \
    R002.0806;27930 R002.0807;28020 R002.0808;28069 R002.0809"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05037 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-372387) 4194304, degreeTerms% "05037 1;05042 -\
    1;16278 -1;16923 -1;18047 -1;18490 -1;17074 -1;18501 -1;21949 -1;22568 -1;22089 -1;22246 -1;22\
    722 -1;22822 -1;24788 -1;25809 -1;26615 -1;26681 -1;18293 -1;22257 -1;25663 -1;25827 -1;19218 \
    -1;22832 -1;26156 -1;26714 -1;27505 -1;27752 -1;27857 -1;27923 -1;27810 -1;27930 -1;28027 -1;2\
    8069 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05042 R002.0834;16278 R002.0836;16923 R002.0779;18047 R002.0811;18490 R002.0781;17074 R002.083\
    7;18501 R002.0783;21949 R002.0813;22568 R002.0785;22089 R002.0827;22246 R002.0787;22722 R002.0\
    815;22822 R002.0789;24788 R002.0829;25809 R002.0791;26615 R002.0817;26681 R002.0793;18293 R002\
    .0838;22257 R002.0795;25663 R002.0839;25827 R002.0797;19218 R002.0840;22832 R002.0799;26156 R0\
    02.0821;26714 R002.0801;27505 R002.0831;27752 R002.0803;27857 R002.0823;27923 R002.0805;27810 \
    R002.0833;27930 R002.0807;28027 R002.0825;28069 R002.0809"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05037 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-19475353) 67108864, degreeTerms% "05037 1;\
    05041 -1;16868 -1;17066 -1;18047 -1;18490 -1;21810 -1;21939 -1;21949 -1;22568 -1;19029 -1;\
    19210 -1;22722 -1;22822 -1;26076 -1;26131 -1;26615 -1;26681 -1;24642 -1;24783 -1;25663 -1;\
    25827 -1;26101 -1;26648 -1;26156 -1;26714 -1;27771 -1;27802 -1;27857 -1;27923 -1;27960 -1;\
    28020 -1;28027 -1;28069 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05041 R002.0834;16868 R002.0810;17066 R002.0780;18047 R002.0811;18490 R002.0781;21810 R002.081\
    2;21939 R002.0784;21949 R002.0813;22568 R002.0785;19029 R002.0814;19210 R002.0788;22722 R002.0\
    815;22822 R002.0789;26076 R002.0816;26131 R002.0792;26615 R002.0817;26681 R002.0793;24642 R002\
    .0818;24783 R002.0796;25663 R002.0839;25827 R002.0797;26101 R002.0820;26648 R002.0800;26156 R0\
    02.0821;26714 R002.0801;27771 R002.0822;27802 R002.0804;27857 R002.0823;27923 R002.0805;27960 \
    R002.0824;28020 R002.0808;28027 R002.0825;28069 R002.0809"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05037 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-810387) 8388608, degreeTerms% "05037 1;05040 -\
    1;16860 -1;18032 -1;17074 -1;18501 -1;21810 -1;21939 -1;21949 -1;22568 -1;24629 -1;25653 -1;24\
    788 -1;25809 -1;26076 -1;26131 -1;26615 -1;26681 -1;19040 -1;22735 -1;19218 -1;22832 -1;26101 \
    -1;26648 -1;26156 -1;26714 -1;27779 -1;27864 -1;27810 -1;27930 -1;27960 -1;28020 -1;28027 -1;2\
    8069 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05040 R002.0834;16860 R002.0847;18032 R002.0782;17074 R002.0837;18501 R002.0783;21810 R002.081\
    2;21939 R002.0784;21949 R002.0813;22568 R002.0785;24629 R002.0848;25653 R002.0790;24788 R002.0\
    829;25809 R002.0791;26076 R002.0816;26131 R002.0792;26615 R002.0817;26681 R002.0793;19040 R002\
    .0842;22735 R002.0798;19218 R002.0840;22832 R002.0799;26101 R002.0820;26648 R002.0800;26156 R0\
    02.0821;26714 R002.0801;27779 R002.0832;27864 R002.0806;27810 R002.0833;27930 R002.0807;27960 \
    R002.0824;28020 R002.0808;28027 R002.0825;28069 R002.0809"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05037 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-5344423) 67108864, degreeTerms% "05037 1;0\
    5039 -1;18067 -1;18288 -1;22089 -1;22246 -1;19029 -1;19210 -1;22722 -1;22822 -1;24629 -1;2\
    5653 -1;24788 -1;25809 -1;26076 -1;26131 -1;26615 -1;26681 -1;27454 -1;27487 -1;27505 -1;2\
    7752 -1;27771 -1;27802 -1;27857 -1;27923 -1;27779 -1;27864 -1;27810 -1;27930 -1;27960 -1;2\
    8020 -1;28027 -1;28069 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05039 R002.0834;18067 R002.0826;18288 R002.0835;22089 R002.0827;22246 R002.0787;19029 R002.081\
    4;19210 R002.0788;22722 R002.0815;22822 R002.0789;24629 R002.0848;25653 R002.0790;24788 R002.0\
    829;25809 R002.0791;26076 R002.0816;26131 R002.0792;26615 R002.0817;26681 R002.0793;27454 R002\
    .0830;27487 R002.0802;27505 R002.0831;27752 R002.0803;27771 R002.0822;27802 R002.0804;27857 R0\
    02.0823;27923 R002.0805;27779 R002.0832;27864 R002.0806;27810 R002.0833;27930 R002.0807;27960 \
    R002.0824;28020 R002.0808;28027 R002.0825;28069 R002.0809"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05037 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (827209) 67108864, degreeTerms% "05037 1;05038 -\
    1;18081 -1;22098 -1;18293 -1;22257 -1;24642 -1;24783 -1;25663 -1;25827 -1;19040 -1;22735 -1;19\
    218 -1;22832 -1;26101 -1;26648 -1;26156 -1;26714 -1;27454 -1;27487 -1;27505 -1;27752 -1;27771 \
    -1;27802 -1;27857 -1;27923 -1;27779 -1;27864 -1;27810 -1;27930 -1;27960 -1;28020 -1;28027 -1;2\
    8069 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05038 R002.0834;18081 R002.0843;22098 R002.0794;18293 R002.0838;22257 R002.0795;24642 R002.081\
    8;24783 R002.0796;25663 R002.0839;25827 R002.0797;19040 R002.0842;22735 R002.0798;19218 R002.0\
    840;22832 R002.0799;26101 R002.0820;26648 R002.0800;26156 R002.0821;26714 R002.0801;27454 R002\
    .0830;27487 R002.0802;27505 R002.0831;27752 R002.0803;27771 R002.0822;27802 R002.0804;27857 R0\
    02.0823;27923 R002.0805;27779 R002.0832;27864 R002.0806;27810 R002.0833;27930 R002.0807;27960 \
    R002.0824;28020 R002.0808;28027 R002.0825;28069 R002.0809"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04816


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01375 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1412403) 67108864, degreeTerms% "01375 1;01385 \
    -1;04101 -1;05621 -1;04351 -1;06744 -1;05619 -1;08422 -1;06743 -1;09274 -1;07216 -1;09949 -1;0\
    7750 -1;10582 -1;09948 -1;11049 -1;10581 -1;11457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01385 P002.0708;04101 P002.0711;04351 R002.0845;05619 P002.0713;06743 P002.0714;05621 P002.071\
    5;06744 R002.0846;08422 P002.0717;09274 P002.0718;07216 P002.0719;07750 P002.0720;09948 P002.0\
    721;10581 P002.0722;09949 P002.0723;10582 P002.0724;11049 P002.0725;11457 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01375 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (3235029) 67108864, degreeTerms% "01375 1;01377 -\
    1;05049 -1;05621 -1;06302 -1;06744 -1;07473 -1;08422 -1;09127 -1;09274 -1;09761 -1;09949 -1;10\
    310 -1;10582 -1;10958 -1;11049 -1;11232 -1;11457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01377 P002.0708;05049 P002.0739;05621 P002.0715;06302 P002.0729;06744 R002.0846;07473 P002.073\
    6;08422 P002.0717;09127 P002.0730;09274 P002.0718;09761 P002.0750;09949 P002.0723;10310 P002.0\
    748;10582 P002.0724;10958 P002.0747;11049 P002.0725;11232 P002.0734;11457 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01375 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-410951) 16777216, degreeTerms% "01375 1;01381 -\
    1;04248 -1;04351 -1;06302 -1;06744 -1;06300 -1;06743 -1;09127 -1;09274 -1;07565 -1;07750 -1;10\
    310 -1;10582 -1;10308 -1;10581 -1;11232 -1;11457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01381 P002.0708;04248 P002.0727;04351 R002.0845;06300 P002.0728;06743 P002.0714;06302 P002.072\
    9;06744 R002.0846;09127 P002.0730;09274 P002.0718;07565 P002.0731;07750 P002.0720;10308 P002.0\
    732;10581 P002.0722;10310 P002.0748;10582 P002.0724;11232 P002.0734;11457 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01375 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (3303917) 33554432, degreeTerms% "01375 1;01378 -\
    1;05047 -1;05619 -1;07473 -1;08422 -1;06300 -1;06743 -1;09127 -1;09274 -1;09759 -1;09948 -1;10\
    958 -1;11049 -1;10308 -1;10581 -1;11232 -1;11457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01378 P002.0708;05047 P002.0735;05619 P002.0713;06300 P002.0728;06743 P002.0714;07473 P002.073\
    6;08422 P002.0717;09127 P002.0730;09274 P002.0718;09759 P002.0749;09948 P002.0721;10308 P002.0\
    732;10581 P002.0722;10958 P002.0747;11049 P002.0725;11232 P002.0734;11457 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01375 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-688679) 8388608, degreeTerms% "01375 1;0137\
    6 -1;07012 -1;07216 -1;09761 -1;09949 -1;07565 -1;07750 -1;10310 -1;10582 -1;09759 -1;0994\
    8 -1;10958 -1;11049 -1;10308 -1;10581 -1;11232 -1;11457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01376 P002.0708;07012 P002.0741;07216 P002.0719;07565 P002.0731;07750 P002.0720;09759 P002.074\
    9;09948 P002.0721;10308 P002.0732;10581 P002.0722;09761 P002.0750;09949 P002.0723;10310 P002.0\
    748;10582 P002.0724;10958 P002.0747;11049 P002.0725;11232 P002.0734;11457 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05044 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-5646093) 67108864, degreeTerms% "05044 1;05\
    050 -1;16271 -1;16929 -1;17069 -1;18491 -1;18040 -1;18506 -1;21942 -1;22569 -1;18289 -1;22\
    250 -1;19212 -1;22825 -1;25655 -1;25810 -1;26133 -1;26682 -1;22104 -1;22268 -1;24773 -1;25\
    828 -1;22751 -1;22841 -1;26649 -1;26715 -1;27489 -1;27753 -1;27804 -1;27924 -1;27865 -1;27\
    931 -1;28021 -1;28070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05050 R002.0834;16271 R002.0778;16929 R002.0779;17069 R002.0780;18491 R002.0781;18040 R002.078\
    2;18506 R002.0783;21942 R002.0784;22569 R002.0785;18289 R002.0786;22250 R002.0787;19212 R002.0\
    788;22825 R002.0789;25655 R002.0790;25810 R002.0791;26133 R002.0792;26682 R002.0793;22104 R002\
    .0794;22268 R002.0795;24773 R002.0796;25828 R002.0797;22751 R002.0798;22841 R002.0799;26649 R0\
    02.0800;26715 R002.0801;27489 R002.0802;27753 R002.0803;27804 R002.0804;27924 R002.0805;27865 \
    R002.0806;27931 R002.0807;28021 R002.0808;28070 R002.0809"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05044 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1141501) 67108864, degreeTerms% "05044 1;05\
    049 -1;16279 -1;16929 -1;18049 -1;18491 -1;17079 -1;18506 -1;21951 -1;22569 -1;22092 -1;22\
    250 -1;22726 -1;22825 -1;24798 -1;25810 -1;26616 -1;26682 -1;18292 -1;22268 -1;25659 -1;25\
    828 -1;19223 -1;22841 -1;26160 -1;26715 -1;27509 -1;27753 -1;27858 -1;27924 -1;27811 -1;27\
    931 -1;28028 -1;28070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05049 R002.0834;16279 R002.0836;16929 R002.0779;18049 R002.0811;18491 R002.0781;17079 R002.083\
    7;18506 R002.0783;21951 R002.0813;22569 R002.0785;22092 R002.0827;22250 R002.0787;22726 R002.0\
    815;22825 R002.0789;24798 R002.0829;25810 R002.0791;26616 R002.0817;26682 R002.0793;18292 R002\
    .0844;22268 R002.0795;25659 R002.0819;25828 R002.0797;19223 R002.0840;22841 R002.0799;26160 R0\
    02.0821;26715 R002.0801;27509 R002.0831;27753 R002.0803;27858 R002.0823;27924 R002.0805;27811 \
    R002.0849;27931 R002.0807;28028 R002.0825;28070 R002.0809"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05044 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-402841) 33554432, degreeTerms% "05044 1;05048 -\
    1;16871 -1;17069 -1;18049 -1;18491 -1;21813 -1;21942 -1;21951 -1;22569 -1;19032 -1;19212 -1;22\
    726 -1;22825 -1;26078 -1;26133 -1;26616 -1;26682 -1;24635 -1;24773 -1;25659 -1;25828 -1;26105 \
    -1;26649 -1;26160 -1;26715 -1;27773 -1;27804 -1;27858 -1;27924 -1;27961 -1;28021 -1;28028 -1;2\
    8070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05048 R002.0834;16871 R002.0810;17069 R002.0780;18049 R002.0811;18491 R002.0781;21813 R002.081\
    2;21942 R002.0784;21951 R002.0813;22569 R002.0785;19032 R002.0814;19212 R002.0788;22726 R002.0\
    815;22825 R002.0789;26078 R002.0816;26133 R002.0792;26616 R002.0817;26682 R002.0793;24635 R002\
    .0818;24773 R002.0796;25659 R002.0819;25828 R002.0797;26105 R002.0820;26649 R002.0800;26160 R0\
    02.0821;26715 R002.0801;27773 R002.0822;27804 R002.0804;27858 R002.0823;27924 R002.0805;27961 \
    R002.0824;28021 R002.0808;28028 R002.0825;28070 R002.0809"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05044 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1704913) 67108864, degreeTerms% "05044 1;05\
    047 -1;16874 -1;18040 -1;17079 -1;18506 -1;21813 -1;21942 -1;21951 -1;22569 -1;24645 -1;25\
    655 -1;24798 -1;25810 -1;26078 -1;26133 -1;26616 -1;26682 -1;19050 -1;22751 -1;19223 -1;22\
    841 -1;26105 -1;26649 -1;26160 -1;26715 -1;27780 -1;27865 -1;27811 -1;27931 -1;27961 -1;28\
    021 -1;28028 -1;28070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05047 R002.0834;16874 R002.0841;18040 R002.0782;17079 R002.0837;18506 R002.0783;21813 R002.081\
    2;21942 R002.0784;21951 R002.0813;22569 R002.0785;24645 R002.0828;25655 R002.0790;24798 R002.0\
    829;25810 R002.0791;26078 R002.0816;26133 R002.0792;26616 R002.0817;26682 R002.0793;19050 R002\
    .0842;22751 R002.0798;19223 R002.0840;22841 R002.0799;26105 R002.0820;26649 R002.0800;26160 R0\
    02.0821;26715 R002.0801;27780 R002.0850;27865 R002.0806;27811 R002.0849;27931 R002.0807;27961 \
    R002.0824;28021 R002.0808;28028 R002.0825;28070 R002.0809"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05044 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4529555) 67108864, degreeTerms% "05044 1;05\
    046 -1;18068 -1;18289 -1;22092 -1;22250 -1;19032 -1;19212 -1;22726 -1;22825 -1;24645 -1;25\
    655 -1;24798 -1;25810 -1;26078 -1;26133 -1;26616 -1;26682 -1;27456 -1;27489 -1;27509 -1;27\
    753 -1;27773 -1;27804 -1;27858 -1;27924 -1;27780 -1;27865 -1;27811 -1;27931 -1;27961 -1;28\
    021 -1;28028 -1;28070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05046 R002.0834;18068 R002.0826;18289 R002.0786;22092 R002.0827;22250 R002.0787;19032 R002.081\
    4;19212 R002.0788;22726 R002.0815;22825 R002.0789;24645 R002.0828;25655 R002.0790;24798 R002.0\
    829;25810 R002.0791;26078 R002.0816;26133 R002.0792;26616 R002.0817;26682 R002.0793;27456 R002\
    .0830;27489 R002.0802;27509 R002.0831;27753 R002.0803;27773 R002.0822;27804 R002.0804;27858 R0\
    02.0823;27924 R002.0805;27780 R002.0850;27865 R002.0806;27811 R002.0849;27931 R002.0807;27961 \
    R002.0824;28021 R002.0808;28028 R002.0825;28070 R002.0809"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05044 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-590745) 33554432, degreeTerms% "05044 1;05\
    045 -1;18073 -1;22104 -1;18292 -1;22268 -1;24635 -1;24773 -1;25659 -1;25828 -1;19050 -1;22\
    751 -1;19223 -1;22841 -1;26105 -1;26649 -1;26160 -1;26715 -1;27456 -1;27489 -1;27509 -1;27\
    753 -1;27773 -1;27804 -1;27858 -1;27924 -1;27780 -1;27865 -1;27811 -1;27931 -1;27961 -1;28\
    021 -1;28028 -1;28070 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05045 R002.0834;18073 R002.0843;22104 R002.0794;18292 R002.0844;22268 R002.0795;24635 R002.081\
    8;24773 R002.0796;25659 R002.0819;25828 R002.0797;19050 R002.0842;22751 R002.0798;19223 R002.0\
    840;22841 R002.0799;26105 R002.0820;26649 R002.0800;26160 R002.0821;26715 R002.0801;27456 R002\
    .0830;27489 R002.0802;27509 R002.0831;27753 R002.0803;27773 R002.0822;27804 R002.0804;27858 R0\
    02.0823;27924 R002.0805;27780 R002.0850;27865 R002.0806;27811 R002.0849;27931 R002.0807;27961 \
    R002.0824;28021 R002.0808;28028 R002.0825;28070 R002.0809"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05051 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (782589) 33554432, degreeTerms% "05051 1;05054 -\
    1;16274 -1;16930 -1;17072 -1;18494 -2;18042 -1;21944 -1;22570 -1;18290 -1;22254 -2;19215 -1;22\
    829 -2;25656 -1;25813 -2;26139 -1;26688 -2;22095 -1;24778 -1;22731 -1;26622 -1;27494 -1;27754 \
    -1;27808 -1;27926 -2;27860 -1;28023 -1;28071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05054 R002.0777;16274 R002.0778;16930 R002.0779;17072 R002.0780;18494 R002.0781;18042 R002.078\
    2;18494 R002.0783;21944 R002.0784;22570 R002.0785;18290 R002.0835;22254 R002.0787;19215 R002.0\
    788;22829 R002.0789;25656 R002.0790;25813 R002.0791;26139 R002.0792;26688 R002.0793;22095 R002\
    .0794;22254 R002.0795;24778 R002.0796;25813 R002.0797;22731 R002.0798;22829 R002.0799;26622 R0\
    02.0800;26688 R002.0801;27494 R002.0802;27754 R002.0803;27808 R002.0804;27926 R002.0805;27860 \
    R002.0806;27926 R002.0807;28023 R002.0808;28071 R002.0809"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05051 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (782589) 33554432, degreeTerms% "05051 1;05054 -\
    1;16274 -1;16930 -1;18042 -1;18494 -2;17072 -1;21944 -1;22570 -1;22095 -1;22254 -2;22731 -1;22\
    829 -2;24778 -1;25813 -2;26622 -1;26688 -2;18290 -1;25656 -1;19215 -1;26139 -1;27494 -1;27754 \
    -1;27860 -1;27926 -2;27808 -1;28023 -1;28071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05054 R002.0777;16274 R002.0778;16930 R002.0779;17072 R002.0780;18494 R002.0781;18042 R002.078\
    2;18494 R002.0783;21944 R002.0784;22570 R002.0785;18290 R002.0835;22254 R002.0787;19215 R002.0\
    788;22829 R002.0789;25656 R002.0790;25813 R002.0791;26139 R002.0792;26688 R002.0793;22095 R002\
    .0794;22254 R002.0795;24778 R002.0796;25813 R002.0797;22731 R002.0798;22829 R002.0799;26622 R0\
    02.0800;26688 R002.0801;27494 R002.0802;27754 R002.0803;27808 R002.0804;27926 R002.0805;27860 \
    R002.0806;27926 R002.0807;28023 R002.0808;28071 R002.0809"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05051 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-261057) 33554432, degreeTerms% "05051 1;05053 \
    -1;16873 -1;17072 -1;18042 -1;18494 -1;21814 -1;21944 -2;22570 -1;19036 -1;19215 -1;22731 -1;2\
    2829 -1;26084 -2;26139 -2;26622 -2;26688 -2;24639 -1;24778 -1;25656 -1;25813 -1;27777 -1;2780\
    8 -1;27860 -1;27926 -1;27962 -1;28023 -2;28071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05053 R002.0777;16873 R002.0810;17072 R002.0780;18042 R002.0811;18494 R002.0781;21814 R002.081\
    2;21944 R002.0784;21944 R002.0813;22570 R002.0785;19036 R002.0814;19215 R002.0788;22731 R002.0\
    815;22829 R002.0789;26084 R002.0816;26139 R002.0792;26622 R002.0817;26688 R002.0793;24639 R002\
    .0818;24778 R002.0796;25656 R002.0819;25813 R002.0797;26084 R002.0820;26622 R002.0800;26139 R0\
    02.0821;26688 R002.0801;27777 R002.0822;27808 R002.0804;27860 R002.0823;27926 R002.0805;27962 \
    R002.0824;28023 R002.0808;28023 R002.0825;28071 R002.0809"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05051 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-261057) 33554432, degreeTerms% "05051 1;05053 \
    -1;16873 -1;18042 -1;17072 -1;18494 -1;21814 -1;21944 -2;22570 -1;24639 -1;25656 -1;24778 -1;2\
    5813 -1;26084 -2;26139 -2;26622 -2;26688 -2;19036 -1;22731 -1;19215 -1;22829 -1;27777 -1;2786\
    0 -1;27808 -1;27926 -1;27962 -1;28023 -2;28071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05053 R002.0777;16873 R002.0810;17072 R002.0780;18042 R002.0811;18494 R002.0781;21814 R002.081\
    2;21944 R002.0784;21944 R002.0813;22570 R002.0785;19036 R002.0814;19215 R002.0788;22731 R002.0\
    815;22829 R002.0789;26084 R002.0816;26139 R002.0792;26622 R002.0817;26688 R002.0793;24639 R002\
    .0818;24778 R002.0796;25656 R002.0819;25813 R002.0797;26084 R002.0820;26622 R002.0800;26139 R0\
    02.0821;26688 R002.0801;27777 R002.0822;27808 R002.0804;27860 R002.0823;27926 R002.0805;27962 \
    R002.0824;28023 R002.0808;28023 R002.0825;28071 R002.0809"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05051 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1170629) 33554432, degreeTerms% "05051 1;0\
    5052 -1;18069 -1;18290 -1;22095 -1;22254 -1;19036 -1;19215 -1;22731 -1;22829 -1;24639 -1;2\
    5656 -1;24778 -1;25813 -1;26084 -1;26139 -1;26622 -1;26688 -1;27460 -1;27494 -2;27754 -1;2\
    7777 -2;27808 -2;27860 -2;27926 -2;27962 -1;28023 -2;28071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05052 R002.0777;18069 R002.0826;18290 R002.0835;22095 R002.0827;22254 R002.0787;19036 R002.081\
    4;19215 R002.0788;22731 R002.0815;22829 R002.0789;24639 R002.0828;25656 R002.0790;24778 R002.0\
    829;25813 R002.0791;26084 R002.0816;26139 R002.0792;26622 R002.0817;26688 R002.0793;27460 R002\
    .0830;27494 R002.0802;27494 R002.0831;27754 R002.0803;27777 R002.0822;27808 R002.0804;27860 R0\
    02.0823;27926 R002.0805;27777 R002.0832;27860 R002.0806;27808 R002.0833;27926 R002.0807;27962 \
    R002.0824;28023 R002.0808;28023 R002.0825;28071 R002.0809"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04832


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05051 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1170629) 33554432, degreeTerms% "05051 1;05052 \
    -1;18069 -1;22095 -1;18290 -1;22254 -1;24639 -1;24778 -1;25656 -1;25813 -1;19036 -1;22731 -1;1\
    9215 -1;22829 -1;26084 -1;26622 -1;26139 -1;26688 -1;27460 -1;27494 -2;27754 -1;27777 -2;2780\
    8 -2;27860 -2;27926 -2;27962 -1;28023 -2;28071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05052 R002.0777;18069 R002.0826;18290 R002.0835;22095 R002.0827;22254 R002.0787;19036 R002.081\
    4;19215 R002.0788;22731 R002.0815;22829 R002.0789;24639 R002.0828;25656 R002.0790;24778 R002.0\
    829;25813 R002.0791;26084 R002.0816;26139 R002.0792;26622 R002.0817;26688 R002.0793;27460 R002\
    .0830;27494 R002.0802;27494 R002.0831;27754 R002.0803;27777 R002.0822;27808 R002.0804;27860 R0\
    02.0823;27926 R002.0805;27777 R002.0832;27860 R002.0806;27808 R002.0833;27926 R002.0807;27962 \
    R002.0824;28023 R002.0808;28023 R002.0825;28071 R002.0809"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01391 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1363267) 67108864, degreeTerms% "01391 1;01405 \
    -1;04112 -1;05642 -1;04356 -1;06757 -1;05626 -1;08435 -1;06749 -1;09293 -1;07234 -1;09977 -1;0\
    7769 -1;10617 -1;09969 -1;11060 -1;10609 -1;11463 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01405 P002.0708;04112 P002.0711;04356 R002.0845;05626 P002.0713;06749 P002.0714;05642 P002.071\
    5;06757 R002.0846;08435 P002.0717;09293 P002.0718;07234 P002.0719;07769 P002.0720;09969 P002.0\
    721;10609 P002.0722;09977 P002.0723;10617 P002.0724;11060 P002.0725;11463 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01391 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-577613) 8388608, degreeTerms% "01391 1;0139\
    3 -1;05060 -1;05642 -1;06323 -1;06757 -1;07467 -1;08435 -1;09137 -1;09293 -1;09777 -1;0997\
    7 -1;10336 -1;10617 -1;10969 -1;11060 -1;11238 -1;11463 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01393 P002.0708;05060 P002.0739;05642 P002.0715;06323 P002.0729;06757 R002.0846;07467 P002.073\
    6;08435 P002.0717;09137 P002.0730;09293 P002.0718;09777 P002.0750;09977 P002.0723;10336 P002.0\
    748;10617 P002.0724;10969 P002.0747;11060 P002.0725;11238 P002.0734;11463 P002.0726"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01391 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4037765) 67108864, degreeTerms% "01391 1;01400 \
    -1;04241 -1;04356 -1;06323 -1;06757 -1;06307 -1;06749 -1;09137 -1;09293 -1;07582 -1;07769 -1;1\
    0336 -1;10617 -1;10327 -1;10609 -1;11238 -1;11463 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01400 P002.0708;04241 P002.0760;04356 R002.0845;06307 P002.0728;06749 P002.0714;06323 P002.072\
    9;06757 R002.0846;09137 P002.0730;09293 P002.0718;07582 P002.0731;07769 P002.0720;10327 P002.0\
    732;10609 P002.0722;10336 P002.0748;10617 P002.0724;11238 P002.0734;11463 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01391 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (600975) 16777216, degreeTerms% "01391 1;0139\
    6 -1;05034 -1;05626 -1;07467 -1;08435 -1;06307 -1;06749 -1;09137 -1;09293 -1;09771 -1;0996\
    9 -1;10969 -1;11060 -1;10327 -1;10609 -1;11238 -1;11463 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01396 P002.0708;05034 P002.0751;05626 P002.0713;06307 P002.0728;06749 P002.0714;07467 P002.073\
    6;08435 P002.0717;09137 P002.0730;09293 P002.0718;09771 P002.0749;09969 P002.0721;10327 P002.0\
    732;10609 P002.0722;10969 P002.0747;11060 P002.0725;11238 P002.0734;11463 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01391 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2884873) 33554432, degreeTerms% "01391 1;01392 \
    -1;07025 -1;07234 -1;09777 -1;09977 -1;07582 -1;07769 -1;10336 -1;10617 -1;09771 -1;09969 -1;1\
    0969 -1;11060 -1;10327 -1;10609 -1;11238 -1;11463 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01392 P002.0708;07025 P002.0741;07234 P002.0719;07582 P002.0731;07769 P002.0720;09771 P002.074\
    9;09969 P002.0721;10327 P002.0732;10609 P002.0722;09777 P002.0750;09977 P002.0723;10336 P002.0\
    748;10617 P002.0724;10969 P002.0747;11060 P002.0725;11238 P002.0734;11463 P002.0726"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05055 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2468505) 67108864, degreeTerms% "05055 1;05\
    061 -1;16275 -1;16931 -1;17071 -1;18496 -1;18043 -1;18508 -1;21945 -1;22573 -1;18291 -1;22\
    252 -1;19214 -1;22827 -1;25658 -1;25816 -1;26138 -1;26689 -1;22102 -1;22263 -1;24777 -1;25\
    831 -1;22746 -1;22838 -1;26650 -1;26716 -1;27493 -1;27755 -1;27807 -1;27927 -1;27866 -1;27\
    932 -1;28024 -1;28072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05061 R002.0834;16275 R002.0778;16931 R002.0779;17071 R002.0780;18496 R002.0781;18043 R002.078\
    2;18508 R002.0783;21945 R002.0784;22573 R002.0785;18291 R002.0786;22252 R002.0787;19214 R002.0\
    788;22827 R002.0789;25658 R002.0790;25816 R002.0791;26138 R002.0792;26689 R002.0793;22102 R002\
    .0794;22263 R002.0795;24777 R002.0796;25831 R002.0797;22746 R002.0798;22838 R002.0799;26650 R0\
    02.0800;26716 R002.0801;27493 R002.0802;27755 R002.0803;27807 R002.0804;27927 R002.0805;27866 \
    R002.0806;27932 R002.0807;28024 R002.0808;28072 R002.0809"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05055 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (2472673) 33554432, degreeTerms% "05055 1;05060 -\
    1;16280 -1;16931 -1;18050 -1;18496 -1;17078 -1;18508 -1;21952 -1;22573 -1;22094 -1;22252 -1;22\
    729 -1;22827 -1;24796 -1;25816 -1;26623 -1;26689 -1;18295 -1;22263 -1;25662 -1;25831 -1;19222 \
    -1;22838 -1;26159 -1;26716 -1;27508 -1;27755 -1;27861 -1;27927 -1;27812 -1;27932 -1;28029 -1;2\
    8072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05060 R002.0834;16280 R002.0836;16931 R002.0779;18050 R002.0811;18496 R002.0781;17078 R002.083\
    7;18508 R002.0783;21952 R002.0813;22573 R002.0785;22094 R002.0827;22252 R002.0787;22729 R002.0\
    815;22827 R002.0789;24796 R002.0829;25816 R002.0791;26623 R002.0817;26689 R002.0793;18295 R002\
    .0844;22263 R002.0795;25662 R002.0819;25831 R002.0797;19222 R002.0840;22838 R002.0799;26159 R0\
    02.0821;26716 R002.0801;27508 R002.0831;27755 R002.0803;27861 R002.0823;27927 R002.0805;27812 \
    R002.0833;27932 R002.0807;28029 R002.0825;28072 R002.0809"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05055 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-903713) 33554432, degreeTerms% "05055 1;05059 -\
    1;16869 -1;17071 -1;18050 -1;18496 -1;21815 -1;21945 -1;21952 -1;22573 -1;19035 -1;19214 -1;22\
    729 -1;22827 -1;26083 -1;26138 -1;26623 -1;26689 -1;24638 -1;24777 -1;25662 -1;25831 -1;26104 \
    -1;26650 -1;26159 -1;26716 -1;27776 -1;27807 -1;27861 -1;27927 -1;27963 -1;28024 -1;28029 -1;2\
    8072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05059 R002.0834;16869 R002.0851;17071 R002.0780;18050 R002.0811;18496 R002.0781;21815 R002.081\
    2;21945 R002.0784;21952 R002.0813;22573 R002.0785;19035 R002.0814;19214 R002.0788;22729 R002.0\
    815;22827 R002.0789;26083 R002.0816;26138 R002.0792;26623 R002.0817;26689 R002.0793;24638 R002\
    .0818;24777 R002.0796;25662 R002.0819;25831 R002.0797;26104 R002.0820;26650 R002.0800;26159 R0\
    02.0821;26716 R002.0801;27776 R002.0822;27807 R002.0804;27861 R002.0823;27927 R002.0805;27963 \
    R002.0824;28024 R002.0808;28029 R002.0825;28072 R002.0809"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05055 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-9272793) 67108864, degreeTerms% "05055 1;05\
    058 -1;16870 -1;18043 -1;17078 -1;18508 -1;21815 -1;21945 -1;21952 -1;22573 -1;24643 -1;25\
    658 -1;24796 -1;25816 -1;26083 -1;26138 -1;26623 -1;26689 -1;19048 -1;22746 -1;19222 -1;22\
    838 -1;26104 -1;26650 -1;26159 -1;26716 -1;27781 -1;27866 -1;27812 -1;27932 -1;27963 -1;28\
    024 -1;28029 -1;28072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05058 R002.0834;16870 R002.0847;18043 R002.0782;17078 R002.0837;18508 R002.0783;21815 R002.081\
    2;21945 R002.0784;21952 R002.0813;22573 R002.0785;24643 R002.0848;25658 R002.0790;24796 R002.0\
    829;25816 R002.0791;26083 R002.0816;26138 R002.0792;26623 R002.0817;26689 R002.0793;19048 R002\
    .0842;22746 R002.0798;19222 R002.0840;22838 R002.0799;26104 R002.0820;26650 R002.0800;26159 R0\
    02.0821;26716 R002.0801;27781 R002.0832;27866 R002.0806;27812 R002.0833;27932 R002.0807;27963 \
    R002.0824;28024 R002.0808;28029 R002.0825;28072 R002.0809"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05055 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-19988265) 67108864, degreeTerms% "05055 1;\
    05057 -1;18072 -1;18291 -1;22094 -1;22252 -1;19035 -1;19214 -1;22729 -1;22827 -1;24643 -1;\
    25658 -1;24796 -1;25816 -1;26083 -1;26138 -1;26623 -1;26689 -1;27459 -1;27493 -1;27508 -1;\
    27755 -1;27776 -1;27807 -1;27861 -1;27927 -1;27781 -1;27866 -1;27812 -1;27932 -1;27963 -1;\
    28024 -1;28029 -1;28072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05057 R002.0834;18072 R002.0826;18291 R002.0786;22094 R002.0827;22252 R002.0787;19035 R002.081\
    4;19214 R002.0788;22729 R002.0815;22827 R002.0789;24643 R002.0848;25658 R002.0790;24796 R002.0\
    829;25816 R002.0791;26083 R002.0816;26138 R002.0792;26623 R002.0817;26689 R002.0793;27459 R002\
    .0830;27493 R002.0802;27508 R002.0831;27755 R002.0803;27776 R002.0822;27807 R002.0804;27861 R0\
    02.0823;27927 R002.0805;27781 R002.0832;27866 R002.0806;27812 R002.0833;27932 R002.0807;27963 \
    R002.0824;28024 R002.0808;28029 R002.0825;28072 R002.0809"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05055 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1149883) 67108864, degreeTerms% "05055 1;0\
    5056 -1;18076 -1;22102 -1;18295 -1;22263 -1;24638 -1;24777 -1;25662 -1;25831 -1;19048 -1;2\
    2746 -1;19222 -1;22838 -1;26104 -1;26650 -1;26159 -1;26716 -1;27459 -1;27493 -1;27508 -1;2\
    7755 -1;27776 -1;27807 -1;27861 -1;27927 -1;27781 -1;27866 -1;27812 -1;27932 -1;27963 -1;2\
    8024 -1;28029 -1;28072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05056 R002.0834;18076 R002.0843;22102 R002.0794;18295 R002.0844;22263 R002.0795;24638 R002.081\
    8;24777 R002.0796;25662 R002.0819;25831 R002.0797;19048 R002.0842;22746 R002.0798;19222 R002.0\
    840;22838 R002.0799;26104 R002.0820;26650 R002.0800;26159 R002.0821;26716 R002.0801;27459 R002\
    .0830;27493 R002.0802;27508 R002.0831;27755 R002.0803;27776 R002.0822;27807 R002.0804;27861 R0\
    02.0823;27927 R002.0805;27781 R002.0832;27866 R002.0806;27812 R002.0833;27932 R002.0807;27963 \
    R002.0824;28024 R002.0808;28029 R002.0825;28072 R002.0809"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00480 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1625609) 67108864, degreeTerms% "00480 1;0048\
    1 -1;01426 -1;02784 -1;01702 -1;03227 -2;02633 -1;03100 -1;03609 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00481 P002.0762;01426 P002.0710;01702 P002.0763;02633 P002.0698;03100 P002.0699;02784 P002.070\
    6;03227 P002.0761;03227 P002.0766;03609 P002.0703"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00480 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1625609) 67108864, degreeTerms% "00480 1;0048\
    1 -1;01426 -1;02784 -1;02633 -1;03227 -2;01702 -1;03100 -1;03609 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00481 P002.0762;01426 P002.0710;01702 P002.0763;02633 P002.0698;03100 P002.0699;02784 P002.070\
    6;03227 P002.0761;03227 P002.0766;03609 P002.0703"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00480 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1070507) 67108864, degreeTerms% "00480 1;0048\
    3 -1;01284 -1;01702 -1;02633 -1;03227 -1;02558 -1;03100 -2;03609 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00483 P002.0762;01284 P002.0708;01702 P002.0763;02558 P002.0697;03100 P002.0699;02633 P002.070\
    5;03227 P002.0761;03100 P002.0701;03609 P002.0703"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00480 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1070507) 67108864, degreeTerms% "00480 1;0048\
    3 -1;01284 -1;02633 -1;01702 -1;03227 -1;02558 -1;03100 -2;03609 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00483 P002.0762;01284 P002.0708;01702 P002.0763;02558 P002.0697;03100 P002.0699;02633 P002.070\
    5;03227 P002.0761;03100 P002.0701;03609 P002.0703"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04848


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01412 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (102383) 67108864, degreeTerms% "01412 1;0141\
    4 -1;05065 -1;05684 -1;07443 -1;08469 -1;06386 -1;06796 -1;09156 -1;09347 -1;09795 -1;1004\
    7 -1;10960 -1;11067 -1;10402 -1;10722 -1;11245 -1;11470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01414 P002.0708;05065 P002.0739;05684 P002.0715;06386 P002.0729;06796 R002.0846;07443 P002.073\
    6;08469 P002.0717;09156 P002.0730;09347 P002.0718;09795 P002.0750;10047 P002.0723;10402 P002.0\
    748;10722 P002.0724;10960 P002.0738;11067 P002.0725;11245 P002.0734;11470 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01412 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (569655) 67108864, degreeTerms% "01412 1;0142\
    6 -1;04118 -1;05684 -1;05647 -1;08469 -1;04362 -1;06796 -1;06768 -1;09347 -1;07276 -1;1004\
    7 -1;10032 -1;11067 -1;07842 -1;10722 -1;10707 -1;11470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01426 P002.0708;04118 P002.0711;04362 R002.0845;05647 P002.0713;06768 P002.0714;05684 P002.071\
    5;06796 R002.0846;08469 P002.0717;09347 P002.0718;07276 P002.0719;07842 P002.0720;10032 P002.0\
    721;10707 P002.0722;10047 P002.0723;10722 P002.0724;11067 P002.0725;11470 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01412 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (571805) 33554432, degreeTerms% "01412 1;0141\
    7 -1;05016 -1;07443 -1;05647 -1;08469 -1;06335 -1;09156 -1;06768 -1;09347 -1;09762 -1;1096\
    0 -1;10032 -1;11067 -1;10374 -1;11245 -1;10707 -1;11470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01417 P002.0708;05016 P002.0751;05647 P002.0713;06335 P002.0728;06768 P002.0714;07443 P002.073\
    6;08469 P002.0717;09156 P002.0730;09347 P002.0718;09762 P002.0737;10032 P002.0721;10374 P002.0\
    732;10707 P002.0722;10960 P002.0738;11067 P002.0725;11245 P002.0734;11470 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01412 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1884035) 33554432, degreeTerms% "01412 1;01421 \
    -1;04212 -1;06386 -1;04362 -1;06796 -1;06335 -1;09156 -1;06768 -1;09347 -1;07595 -1;10402 -1;0\
    7842 -1;10722 -1;10374 -1;11245 -1;10707 -1;11470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01421 P002.0708;04212 P002.0760;04362 R002.0845;06335 P002.0728;06768 P002.0714;06386 P002.072\
    9;06796 R002.0846;09156 P002.0730;09347 P002.0718;07595 P002.0764;07842 P002.0720;10374 P002.0\
    732;10707 P002.0722;10402 P002.0748;10722 P002.0724;11245 P002.0734;11470 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01412 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4713387) 67108864, degreeTerms% "01412 1;01413 \
    -1;07072 -1;09795 -1;07276 -1;10047 -1;09762 -1;10960 -1;10032 -1;11067 -1;07595 -1;10402 -1;0\
    7842 -1;10722 -1;10374 -1;11245 -1;10707 -1;11470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01413 P002.0708;07072 P002.0741;07276 P002.0719;07595 P002.0764;07842 P002.0720;09762 P002.073\
    7;10032 P002.0721;10374 P002.0732;10707 P002.0722;09795 P002.0750;10047 P002.0723;10402 P002.0\
    748;10722 P002.0724;10960 P002.0738;11067 P002.0725;11245 P002.0734;11470 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05062 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1206063) 16777216, degreeTerms% "05062 1;05065 \
    -1;16281 -1;16932 -1;17076 -1;18511 -2;18052 -1;21954 -1;22577 -1;18296 -1;22261 -2;19221 -1;2\
    2836 -2;25666 -1;25837 -2;26158 -1;26717 -2;22101 -1;24795 -1;22744 -1;26651 -1;27507 -1;2775\
    6 -1;27811 -1;27933 -2;27867 -1;28030 -1;28073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05065 R002.0777;16281 R002.0778;16932 R002.0779;17076 R002.0780;18511 R002.0781;18052 R002.078\
    2;18511 R002.0783;21954 R002.0784;22577 R002.0785;18296 R002.0786;22261 R002.0787;19221 R002.0\
    788;22836 R002.0789;25666 R002.0790;25837 R002.0791;26158 R002.0792;26717 R002.0793;22101 R002\
    .0794;22261 R002.0795;24795 R002.0796;25837 R002.0797;22744 R002.0798;22836 R002.0799;26651 R0\
    02.0800;26717 R002.0801;27507 R002.0802;27756 R002.0803;27811 R002.0804;27933 R002.0805;27867 \
    R002.0806;27933 R002.0807;28030 R002.0808;28073 R002.0809"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05062 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1206063) 16777216, degreeTerms% "05062 1;05065 \
    -1;16281 -1;16932 -1;18052 -1;18511 -2;17076 -1;21954 -1;22577 -1;22101 -1;22261 -2;22744 -1;2\
    2836 -2;24795 -1;25837 -2;26651 -1;26717 -2;18296 -1;25666 -1;19221 -1;26158 -1;27507 -1;2775\
    6 -1;27867 -1;27933 -2;27811 -1;28030 -1;28073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05065 R002.0777;16281 R002.0778;16932 R002.0779;17076 R002.0780;18511 R002.0781;18052 R002.078\
    2;18511 R002.0783;21954 R002.0784;22577 R002.0785;18296 R002.0786;22261 R002.0787;19221 R002.0\
    788;22836 R002.0789;25666 R002.0790;25837 R002.0791;26158 R002.0792;26717 R002.0793;22101 R002\
    .0794;22261 R002.0795;24795 R002.0796;25837 R002.0797;22744 R002.0798;22836 R002.0799;26651 R0\
    02.0800;26717 R002.0801;27507 R002.0802;27756 R002.0803;27811 R002.0804;27933 R002.0805;27867 \
    R002.0806;27933 R002.0807;28030 R002.0808;28073 R002.0809"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05062 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-63671) 16777216, degreeTerms% "05062 1;0506\
    4 -1;16866 -1;17076 -1;18052 -1;18511 -1;21818 -1;21954 -2;22577 -1;19047 -1;19221 -1;2274\
    4 -1;22836 -1;26103 -2;26158 -2;26651 -2;26717 -2;24641 -1;24795 -1;25666 -1;25837 -1;2778\
    0 -1;27811 -1;27867 -1;27933 -1;27964 -1;28030 -2;28073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05064 R002.0777;16866 R002.0851;17076 R002.0780;18052 R002.0811;18511 R002.0781;21818 R002.081\
    2;21954 R002.0784;21954 R002.0813;22577 R002.0785;19047 R002.0814;19221 R002.0788;22744 R002.0\
    815;22836 R002.0789;26103 R002.0816;26158 R002.0792;26651 R002.0817;26717 R002.0793;24641 R002\
    .0852;24795 R002.0796;25666 R002.0819;25837 R002.0797;26103 R002.0820;26651 R002.0800;26158 R0\
    02.0821;26717 R002.0801;27780 R002.0822;27811 R002.0804;27867 R002.0823;27933 R002.0805;27964 \
    R002.0824;28030 R002.0808;28030 R002.0825;28073 R002.0809"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05062 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-63671) 16777216, degreeTerms% "05062 1;0506\
    4 -1;16866 -1;18052 -1;17076 -1;18511 -1;21818 -1;21954 -2;22577 -1;24641 -1;25666 -1;2479\
    5 -1;25837 -1;26103 -2;26158 -2;26651 -2;26717 -2;19047 -1;22744 -1;19221 -1;22836 -1;2778\
    0 -1;27867 -1;27811 -1;27933 -1;27964 -1;28030 -2;28073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05064 R002.0777;16866 R002.0851;17076 R002.0780;18052 R002.0811;18511 R002.0781;21818 R002.081\
    2;21954 R002.0784;21954 R002.0813;22577 R002.0785;19047 R002.0814;19221 R002.0788;22744 R002.0\
    815;22836 R002.0789;26103 R002.0816;26158 R002.0792;26651 R002.0817;26717 R002.0793;24641 R002\
    .0852;24795 R002.0796;25666 R002.0819;25837 R002.0797;26103 R002.0820;26651 R002.0800;26158 R0\
    02.0821;26717 R002.0801;27780 R002.0822;27811 R002.0804;27867 R002.0823;27933 R002.0805;27964 \
    R002.0824;28030 R002.0808;28030 R002.0825;28073 R002.0809"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05062 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-123247) 67108864, degreeTerms% "05062 1;05063 -\
    1;18082 -1;18296 -1;22101 -1;22261 -1;19047 -1;19221 -1;22744 -1;22836 -1;24641 -1;25666 -1;24\
    795 -1;25837 -1;26103 -1;26158 -1;26651 -1;26717 -1;27464 -1;27507 -2;27756 -1;27780 -2;27811 \
    -2;27867 -2;27933 -2;27964 -1;28030 -2;28073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05063 R002.0777;18082 R002.0826;18296 R002.0786;22101 R002.0827;22261 R002.0787;19047 R002.081\
    4;19221 R002.0788;22744 R002.0815;22836 R002.0789;24641 R002.0848;25666 R002.0790;24795 R002.0\
    829;25837 R002.0791;26103 R002.0816;26158 R002.0792;26651 R002.0817;26717 R002.0793;27464 R002\
    .0830;27507 R002.0802;27507 R002.0831;27756 R002.0803;27780 R002.0822;27811 R002.0804;27867 R0\
    02.0823;27933 R002.0805;27780 R002.0832;27867 R002.0806;27811 R002.0833;27933 R002.0807;27964 \
    R002.0824;28030 R002.0808;28030 R002.0825;28073 R002.0809"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05062 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-123247) 67108864, degreeTerms% "05062 1;05063 \
    -1;18082 -1;22101 -1;18296 -1;22261 -1;24641 -1;24795 -1;25666 -1;25837 -1;19047 -1;22744 -1;1\
    9221 -1;22836 -1;26103 -1;26651 -1;26158 -1;26717 -1;27464 -1;27507 -2;27756 -1;27780 -2;2781\
    1 -2;27867 -2;27933 -2;27964 -1;28030 -2;28073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05063 R002.0777;18082 R002.0826;18296 R002.0786;22101 R002.0827;22261 R002.0787;19047 R002.081\
    4;19221 R002.0788;22744 R002.0815;22836 R002.0789;24641 R002.0848;25666 R002.0790;24795 R002.0\
    829;25837 R002.0791;26103 R002.0816;26158 R002.0792;26651 R002.0817;26717 R002.0793;27464 R002\
    .0830;27507 R002.0802;27507 R002.0831;27756 R002.0803;27780 R002.0822;27811 R002.0804;27867 R0\
    02.0823;27933 R002.0805;27780 R002.0832;27867 R002.0806;27811 R002.0833;27933 R002.0807;27964 \
    R002.0824;28030 R002.0808;28030 R002.0825;28073 R002.0809"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00084 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3100753) 67108864, degreeTerms% "00084 1;0008\
    7 -1;00295 -1;00537 -1;00598 -1;00690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00087 P001.0603;00295 P001.0481;00537 P001.0478;00598 P001.0482;00690 P001.0480"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3100753) 67108864, degreeTerms% "00084 1;0008\
    7 -1;00295 -1;00537 -1;00598 -1;00690 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00084 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2672775) 33554432, degreeTerms% "00084 1;0008\
    5 -1;00456 -1;00598 -2;00690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00085 P001.0443;00456 P001.0483;00598 P001.0482;00598 P001.0479;00690 P001.0480"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00280 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-102553) 16777216, degreeTerms% "00280 1;00286 \
    -1;01115 -1;02561 -1;01454 -1;02797 -1;02039 -1;03096 -1;02284 -1;03342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00286 P001.0481;01115 P001.0572;01454 P001.0524;02039 P001.0532;02284 P001.0526;02561 P001.057\
    3;02797 P001.0528;03096 P001.0534;03342 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00280 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (220083) 67108864, degreeTerms% "00280 1;00281 -\
    1;01972 -1;02561 -1;02429 -1;02797 -1;02721 -1;03096 -1;02928 -1;03342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00281 P001.0481;01972 P001.0537;02429 P003.0965;02561 P001.0573;02797 P001.0528;02721 P001.053\
    6;02928 P001.0529;03096 P001.0534;03342 P001.0530"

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

end EN.Certificate.ReplayDegreeRows.Rows04848
end
end
