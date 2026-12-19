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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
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
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum2

public import LeanPool.ErdosNesetril.Replay.Keys.P000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008

public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P043

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0060 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03840


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04694 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-327871) 16777216, degreeTerms% "04694 1;04700 -\
    1;16176 -1;16694 -1;16701 -1;17942 -1;16773 -1;18083 -1;21643 -1;21858 -1;16778 -1;21649 -1;18\
    098 -1;21875 -1;18282 -1;22235 -1;22243 -1;24243 -1;21752 -1;21822 -1;21843 -1;22483 -1;24488 \
    -1;24654 -1;24741 -1;24841 -1;24495 -1;24746 -1;24662 -1;24846 -1;24873 -1;24971 -1;24976 -1;2\
    5046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04700 R001.0381;16176 R001.0382;16694 R001.0383;16701 R001.0384;17942 R001.0385;16773 R001.038\
    6;18083 R001.0387;21643 R001.0388;21858 R001.0389;16778 R001.0390;21649 R001.0391;18098 R001.0\
    392;21875 R001.0393;18282 R001.0394;22235 R001.0395;22243 R001.0396;24243 R001.0397;21752 R001\
    .0398;21822 R001.0399;21843 R001.0400;22483 R001.0401;24488 R001.0402;24654 R001.0403;24741 R0\
    01.0404;24841 R001.0405;24495 R001.0406;24746 R001.0407;24662 R001.0408;24846 R001.0409;24873 \
    R001.0410;24971 R001.0411;24976 R001.0412;25046 R001.0413"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04694 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4487759) 67108864, degreeTerms% "04694 1;04\
    699 -1;16214 -1;16694 -1;16859 -1;17942 -1;17975 -1;18083 -1;21801 -1;21858 -1;21627 -1;21\
    649 -1;21806 -1;21875 -1;22145 -1;22235 -1;24212 -1;24243 -1;18055 -1;21822 -1;18829 -1;22\
    483 -1;24627 -1;24654 -1;24786 -1;24841 -1;24701 -1;24746 -1;24791 -1;24846 -1;24916 -1;24\
    971 -1;25008 -1;25046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04699 R001.0381;16214 R001.0414;16694 R001.0383;16859 R001.0415;17942 R001.0385;17975 R001.041\
    6;18083 R001.0387;21801 R001.0417;21858 R001.0389;21627 R001.0418;21649 R001.0391;21806 R001.0\
    419;21875 R001.0393;22145 R001.0420;22235 R001.0395;24212 R001.0421;24243 R001.0397;18055 R001\
    .0422;21822 R001.0399;18829 R001.0423;22483 R001.0401;24627 R001.0424;24654 R001.0403;24786 R0\
    01.0425;24841 R001.0405;24701 R001.0426;24746 R001.0407;24791 R001.0427;24846 R001.0409;24916 \
    R001.0428;24971 R001.0411;25008 R001.0429;25046 R001.0413"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04694 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-6392157) 67108864, degreeTerms% "04694 1;04\
    698 -1;16224 -1;16701 -1;16859 -1;17942 -1;21621 -1;21643 -1;21801 -1;21858 -1;17979 -1;18\
    098 -1;21806 -1;21875 -1;22153 -1;22243 -1;24212 -1;24243 -1;18073 -1;21843 -1;18829 -1;22\
    483 -1;24696 -1;24741 -1;24786 -1;24841 -1;24635 -1;24662 -1;24791 -1;24846 -1;24921 -1;24\
    976 -1;25008 -1;25046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04698 R001.0381;16224 R001.0430;16701 R001.0384;16859 R001.0415;17942 R001.0385;21621 R001.043\
    1;21643 R001.0388;21801 R001.0417;21858 R001.0389;17979 R001.0432;18098 R001.0392;21806 R001.0\
    419;21875 R001.0393;22153 R001.0433;22243 R001.0396;24212 R001.0421;24243 R001.0397;18073 R001\
    .0434;21843 R001.0400;18829 R001.0423;22483 R001.0401;24696 R001.0435;24741 R001.0404;24786 R0\
    01.0425;24841 R001.0405;24635 R001.0436;24662 R001.0408;24791 R001.0427;24846 R001.0409;24921 \
    R001.0437;24976 R001.0412;25008 R001.0429;25046 R001.0413"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04694 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (5298855) 67108864, degreeTerms% "04694 1;04697 -\
    1;16673 -1;16773 -1;17975 -1;18083 -1;21621 -1;21643 -1;21801 -1;21858 -1;18200 -1;18282 -1;22\
    145 -1;22235 -1;22153 -1;22243 -1;24212 -1;24243 -1;24462 -1;24488 -1;24627 -1;24654 -1;24696 \
    -1;24741 -1;24786 -1;24841 -1;24856 -1;24873 -1;24916 -1;24971 -1;24921 -1;24976 -1;25008 -1;2\
    5046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04697 R001.0381;16673 R001.0438;16773 R001.0386;17975 R001.0416;18083 R001.0387;21621 R001.043\
    1;21643 R001.0388;21801 R001.0417;21858 R001.0389;18200 R001.0439;18282 R001.0394;22145 R001.0\
    420;22235 R001.0395;22153 R001.0433;22243 R001.0396;24212 R001.0421;24243 R001.0397;24462 R001\
    .0440;24488 R001.0402;24627 R001.0424;24654 R001.0403;24696 R001.0435;24741 R001.0404;24786 R0\
    01.0425;24841 R001.0405;24856 R001.0441;24873 R001.0410;24916 R001.0428;24971 R001.0411;24921 \
    R001.0437;24976 R001.0412;25008 R001.0429;25046 R001.0413"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04694 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (824613) 16777216, degreeTerms% "04694 1;0469\
    6 -1;16679 -1;16778 -1;21627 -1;21649 -1;17979 -1;18098 -1;21806 -1;21875 -1;18200 -1;1828\
    2 -1;22145 -1;22235 -1;22153 -1;22243 -1;24212 -1;24243 -1;24467 -1;24495 -1;24701 -1;2474\
    6 -1;24635 -1;24662 -1;24791 -1;24846 -1;24856 -1;24873 -1;24916 -1;24971 -1;24921 -1;2497\
    6 -1;25008 -1;25046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04696 R001.0381;16679 R001.0442;16778 R001.0390;21627 R001.0418;21649 R001.0391;17979 R001.043\
    2;18098 R001.0392;21806 R001.0419;21875 R001.0393;18200 R001.0439;18282 R001.0394;22145 R001.0\
    420;22235 R001.0395;22153 R001.0433;22243 R001.0396;24212 R001.0421;24243 R001.0397;24467 R001\
    .0443;24495 R001.0406;24701 R001.0426;24746 R001.0407;24635 R001.0436;24662 R001.0408;24791 R0\
    01.0427;24846 R001.0409;24856 R001.0441;24873 R001.0410;24916 R001.0428;24971 R001.0411;24921 \
    R001.0437;24976 R001.0412;25008 R001.0429;25046 R001.0413"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04694 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (3861737) 67108864, degreeTerms% "04694 1;04695 -\
    1;17918 -1;21752 -1;18055 -1;21822 -1;18073 -1;21843 -1;18829 -1;22483 -1;24462 -1;24488 -1;24\
    627 -1;24654 -1;24696 -1;24741 -1;24786 -1;24841 -1;24467 -1;24495 -1;24701 -1;24746 -1;24635 \
    -1;24662 -1;24791 -1;24846 -1;24856 -1;24873 -1;24916 -1;24971 -1;24921 -1;24976 -1;25008 -1;2\
    5046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04695 R001.0381;17918 R001.0444;21752 R001.0398;18055 R001.0422;21822 R001.0399;18073 R001.043\
    4;21843 R001.0400;18829 R001.0423;22483 R001.0401;24462 R001.0440;24488 R001.0402;24627 R001.0\
    424;24654 R001.0403;24696 R001.0435;24741 R001.0404;24786 R001.0425;24841 R001.0405;24467 R001\
    .0443;24495 R001.0406;24701 R001.0426;24746 R001.0407;24635 R001.0436;24662 R001.0408;24791 R0\
    01.0427;24846 R001.0409;24856 R001.0441;24873 R001.0410;24916 R001.0428;24971 R001.0411;24921 \
    R001.0437;24976 R001.0412;25008 R001.0429;25046 R001.0413"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00060 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-6789727) 33554432, degreeTerms% "00060 1;00065 \
    -1;00156 -1;00355 -2;00626 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00065 P001.0442;00156 P001.0448;00355 P001.0445;00355 P001.0449;00626 P001.0447"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00060 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1006247) 33554432, degreeTerms% "00060 1;00061 \
    -1;00207 -1;00355 -1;00505 -1;00626 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00061 P001.0599;00207 P001.0444;00355 P001.0445;00505 P001.0446;00626 P001.0447"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1006247) 33554432, degreeTerms% "00060 1;00061 \
    -1;00207 -1;00355 -1;00505 -1;00626 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00201 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (5458243) 67108864, degreeTerms% "00201 1;00211 -\
    1;00782 -1;01877 -1;01157 -1;02119 -1;01325 -1;02657 -1;02081 -1;03045 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00211 P001.0464;00782 P001.0452;01157 P001.0453;01325 P001.0454;02081 P001.0455;01877 P001.045\
    6;02119 P001.0457;02657 P001.0458;03045 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00201 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2567589) 33554432, degreeTerms% "00201 1;0020\
    2 -1;01049 -1;01877 -1;01343 -1;02119 -1;02536 -1;02657 -1;02704 -1;03045 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00202 P001.0464;01049 P001.0468;01877 P001.0456;01343 P001.0466;02119 P001.0457;02536 P001.046\
    2;02657 P001.0458;02704 P001.0463;03045 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00201 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-981601) 67108864, degreeTerms% "00201 1;00207 \
    -1;00795 -1;01157 -1;01343 -1;02119 -1;01860 -1;02081 -1;02704 -1;03045 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00207 P001.0464;00795 P001.0465;01157 P001.0453;01860 P001.0461;02081 P001.0455;01343 P001.046\
    6;02119 P001.0457;02704 P001.0463;03045 P001.0459"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00201 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2899137) 16777216, degreeTerms% "00201 1;0020\
    4 -1;01034 -1;01325 -1;02536 -1;02657 -1;01860 -1;02081 -1;02704 -1;03045 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00204 P001.0464;01034 P001.0460;01325 P001.0454;01860 P001.0461;02081 P001.0455;02536 P001.046\
    2;02657 P001.0458;02704 P001.0463;03045 P001.0459"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01043 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5041547) 67108864, degreeTerms% "01043 1;0104\
    5 -1;04705 -1;05091 -2;05844 -1;07023 -2;08258 -2;08559 -2;08750 -2;09769 -1;09998 -2;10194 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01045 P002.0645;04705 P001.0633;05091 P001.0611;05091 P001.0626;05844 P001.0612;07023 P001.063\
    4;08258 P001.0615;08559 P001.0628;08750 P001.0616;07023 P001.0635;08559 P001.0619;08258 P001.0\
    630;08750 P001.0620;09769 P001.0636;09998 P001.0623;09998 P001.0632;10194 P001.0624"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01043 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (843445) 67108864, degreeTerms% "01043 1;01049 -\
    1;03913 -1;05091 -1;04232 -1;05844 -1;05445 -1;08258 -1;06286 -2;08750 -2;05989 -1;08559 -1;09\
    569 -1;09998 -1;09722 -1;10194 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01049 P002.0645;03913 P001.0609;04232 P001.0610;05091 P001.0611;05844 P001.0612;05445 P001.061\
    3;06286 P001.0614;08258 P001.0615;08750 P001.0616;05989 P001.0617;06286 P001.0618;08559 P001.0\
    619;08750 P001.0620;09569 P001.0621;09722 P001.0622;09998 P001.0623;10194 P001.0624"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01043 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (843445) 67108864, degreeTerms% "01043 1;01049 -\
    1;03913 -1;05091 -1;04232 -1;05844 -1;05989 -1;08559 -1;06286 -2;08750 -2;05445 -1;08258 -1;09\
    569 -1;09998 -1;09722 -1;10194 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01049 P002.0645;03913 P001.0609;04232 P001.0610;05091 P001.0611;05844 P001.0612;05445 P001.061\
    3;06286 P001.0614;08258 P001.0615;08750 P001.0616;05989 P001.0617;06286 P001.0618;08559 P001.0\
    619;08750 P001.0620;09569 P001.0621;09722 P001.0622;09998 P001.0623;10194 P001.0624"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03840
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03856


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01043 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1600109) 33554432, degreeTerms% "01043 1;01044 \
    -1;04964 -1;07023 -1;05445 -1;08258 -1;05989 -1;08559 -1;06286 -1;08750 -1;09500 -1;09769 -1;0\
    9569 -2;09998 -2;09722 -1;10194 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01044 P002.0645;04964 P001.0637;05445 P001.0613;05989 P001.0627;06286 P001.0614;07023 P001.063\
    4;08258 P001.0615;08559 P001.0628;08750 P001.0616;09500 P001.0638;09569 P001.0621;09569 P002.0\
    642;09722 P001.0622;09769 P001.0636;09998 P001.0623;09998 P001.0632;10194 P001.0624"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01043 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1600109) 33554432, degreeTerms% "01043 1;01044 \
    -1;04964 -1;07023 -1;05989 -1;08559 -1;05445 -1;08258 -1;06286 -1;08750 -1;09500 -1;09769 -1;0\
    9569 -2;09998 -2;09722 -1;10194 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01044 P002.0645;04964 P001.0637;05445 P001.0613;05989 P001.0627;06286 P001.0614;07023 P001.063\
    4;08258 P001.0615;08559 P001.0628;08750 P001.0616;09500 P001.0638;09569 P001.0621;09569 P002.0\
    642;09722 P001.0622;09769 P001.0636;09998 P001.0623;09998 P001.0632;10194 P001.0624"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00147 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-86151) 33554432, degreeTerms% "00147 1;0015\
    6 -1;00744 -1;00916 -2;01547 -1;00960 -1;01564 -2;01797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00156 P001.0448;00744 P003.1205;00916 P001.0585;00916 P001.0586;01547 P001.0587;00960 P003.120\
    6;01564 P001.0589;01564 P001.0590;01797 P001.0591"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00147 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (6096243) 67108864, degreeTerms% "00147 1;00149 -\
    1;00777 -1;00916 -1;01299 -1;01547 -1;01316 -1;01564 -1;01716 -1;01797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00149 P001.0600;00777 P001.0596;00916 P001.0585;01299 P001.0597;01547 P001.0587;01316 P001.059\
    3;01564 P001.0589;01716 P001.0595;01797 P001.0591"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (6096243) 67108864, degreeTerms% "00147 1;00149 -\
    1;00777 -1;00916 -1;01299 -1;01547 -1;01316 -1;01564 -1;01716 -1;01797 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00147 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-5872849) 67108864, degreeTerms% "00147 1;00148 \
    -1;00826 -1;00960 -1;01316 -2;01564 -2;01716 -1;01797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00148 P001.0448;00826 P001.0592;00960 P003.1206;01316 P001.0593;01564 P001.0589;01316 P001.059\
    4;01564 P001.0590;01716 P001.0595;01797 P001.0591"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00768 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-348161) 67108864, degreeTerms% "00768 1;00782 -\
    1;03802 -1;04761 -1;03981 -1;05230 -1;04081 -1;05548 -1;04573 -1;06468 -1;04765 -1;07137 -1;05\
    235 -1;07505 -1;05554 -1;07656 -1;06474 -1;08030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00782 P001.0452;03802 P001.0501;03981 P001.0502;04081 P001.0503;04573 P001.0504;04761 P001.048\
    6;05230 P001.0488;05548 P001.0490;06468 P001.0492;04765 P001.0505;05235 P001.0506;05554 P001.0\
    507;06474 P001.0508;07137 P001.0494;07505 P001.0496;07656 P001.0498;08030 P001.0500"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00768 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-815241) 67108864, degreeTerms% "00768 1;00770 -\
    1;04704 -1;04761 -1;04997 -1;05230 -1;05418 -1;05548 -1;06216 -1;06468 -1;07019 -1;07137 -1;07\
    415 -1;07505 -1;07572 -1;07656 -1;07830 -1;08030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00770 P001.0452;04704 P001.0522;04761 P001.0486;04997 P001.0487;05230 P001.0488;05418 P004.130\
    2;05548 P001.0490;06216 P001.0491;06468 P001.0492;07019 P001.0493;07137 P001.0494;07415 P001.0\
    495;07505 P001.0496;07572 P001.0497;07656 P001.0498;07830 P001.0499;08030 P001.0500"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00768 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1771595) 67108864, degreeTerms% "00768 1;00777 \
    -1;03878 -1;03981 -1;04997 -1;05230 -1;04499 -1;04573 -1;06216 -1;06468 -1;05002 -1;05235 -1;0\
    7415 -1;07505 -1;06222 -1;06474 -1;07830 -1;08030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00777 P001.0452;03878 P001.0509;03981 P001.0502;04499 P001.0510;04573 P001.0504;04997 P001.048\
    7;05230 P001.0488;06216 P001.0491;06468 P001.0492;05002 P001.0511;05235 P001.0506;06222 P001.0\
    512;06474 P001.0508;07415 P001.0495;07505 P001.0496;07830 P001.0499;08030 P001.0500"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00768 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (151265) 33554432, degreeTerms% "00768 1;0077\
    3 -1;03905 -1;04081 -1;05418 -1;05548 -1;04499 -1;04573 -1;06216 -1;06468 -1;05422 -1;0555\
    4 -1;07572 -1;07656 -1;06222 -1;06474 -1;07830 -1;08030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00773 P001.0452;03905 P001.0513;04081 P001.0503;04499 P001.0510;04573 P001.0504;05418 P004.130\
    2;05548 P001.0490;06216 P001.0491;06468 P001.0492;05422 P004.1303;05554 P001.0507;06222 P001.0\
    512;06474 P001.0508;07572 P001.0497;07656 P001.0498;07830 P001.0499;08030 P001.0500"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00768 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-492677) 8388608, degreeTerms% "00768 1;00769 -\
    1;04707 -1;04765 -1;07019 -1;07137 -1;05002 -1;05235 -1;07415 -1;07505 -1;05422 -1;05554 -1;07\
    572 -1;07656 -1;06222 -1;06474 -1;07830 -1;08030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00769 P001.0452;04707 P001.0515;04765 P001.0505;05002 P001.0511;05235 P001.0506;05422 P004.130\
    3;05554 P001.0507;06222 P001.0512;06474 P001.0508;07019 P001.0493;07137 P001.0494;07415 P001.0\
    495;07505 P001.0496;07572 P001.0497;07656 P001.0498;07830 P001.0499;08030 P001.0500"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04701 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-681261) 33554432, degreeTerms% "04701 1;04705 \
    -1;16177 -1;16695 -2;17943 -1;16774 -2;18085 -2;21644 -2;21860 -2;18283 -1;22236 -2;24244 -1;2\
    1754 -1;21825 -2;22486 -1;24489 -2;24655 -2;24742 -2;24842 -2;24874 -1;24972 -2;25047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04705 R001.0445;16177 R001.0382;16695 R001.0383;16695 R001.0384;17943 R001.0385;16774 R001.038\
    6;18085 R001.0387;21644 R001.0388;21860 R001.0389;16774 R001.0390;21644 R001.0391;18085 R001.0\
    392;21860 R001.0393;18283 R001.0394;22236 R001.0395;22236 R001.0396;24244 R001.0397;21754 R001\
    .0398;21825 R001.0399;21825 R001.0400;22486 R001.0401;24489 R001.0402;24655 R001.0403;24742 R0\
    01.0404;24842 R001.0405;24489 R001.0406;24742 R001.0407;24655 R001.0408;24842 R001.0409;24874 \
    R001.0410;24972 R001.0411;24972 R001.0412;25047 R001.0413"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04701 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-758541) 33554432, degreeTerms% "04701 1;04704 \
    -1;16216 -1;16695 -1;16862 -1;17943 -1;17976 -1;18085 -1;21802 -2;21860 -2;21622 -1;21644 -1;2\
    2146 -1;22236 -1;24213 -1;24244 -1;18058 -1;21825 -1;18832 -1;22486 -1;24628 -1;24655 -1;2478\
    7 -2;24842 -2;24697 -1;24742 -1;24917 -1;24972 -1;25009 -1;25047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04704 R001.0445;16216 R001.0414;16695 R001.0383;16862 R001.0415;17943 R001.0385;17976 R001.041\
    6;18085 R001.0387;21802 R001.0417;21860 R001.0389;21622 R001.0418;21644 R001.0391;21802 R001.0\
    419;21860 R001.0393;22146 R001.0420;22236 R001.0395;24213 R001.0421;24244 R001.0397;18058 R001\
    .0422;21825 R001.0399;18832 R001.0423;22486 R001.0401;24628 R001.0424;24655 R001.0403;24787 R0\
    01.0425;24842 R001.0405;24697 R001.0426;24742 R001.0407;24787 R001.0427;24842 R001.0409;24917 \
    R001.0428;24972 R001.0411;25009 R001.0429;25047 R001.0413"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04701 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-758541) 33554432, degreeTerms% "04701 1;04704 \
    -1;16216 -1;16695 -1;16862 -1;17943 -1;21622 -1;21644 -1;21802 -2;21860 -2;17976 -1;18085 -1;2\
    2146 -1;22236 -1;24213 -1;24244 -1;18058 -1;21825 -1;18832 -1;22486 -1;24697 -1;24742 -1;2478\
    7 -2;24842 -2;24628 -1;24655 -1;24917 -1;24972 -1;25009 -1;25047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04704 R001.0445;16216 R001.0414;16695 R001.0383;16862 R001.0415;17943 R001.0385;17976 R001.041\
    6;18085 R001.0387;21802 R001.0417;21860 R001.0389;21622 R001.0418;21644 R001.0391;21802 R001.0\
    419;21860 R001.0393;22146 R001.0420;22236 R001.0395;24213 R001.0421;24244 R001.0397;18058 R001\
    .0422;21825 R001.0399;18832 R001.0423;22486 R001.0401;24628 R001.0424;24655 R001.0403;24787 R0\
    01.0425;24842 R001.0405;24697 R001.0426;24742 R001.0407;24787 R001.0427;24842 R001.0409;24917 \
    R001.0428;24972 R001.0411;25009 R001.0429;25047 R001.0413"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04701 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-562177) 67108864, degreeTerms% "04701 1;04703 \
    -1;16674 -1;16774 -1;17976 -1;18085 -1;21622 -1;21644 -1;21802 -1;21860 -1;18201 -1;18283 -1;2\
    2146 -2;22236 -2;24213 -1;24244 -1;24463 -1;24489 -1;24628 -1;24655 -1;24697 -1;24742 -1;2478\
    7 -1;24842 -1;24857 -1;24874 -1;24917 -2;24972 -2;25009 -1;25047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04703 R001.0445;16674 R001.0438;16774 R001.0386;17976 R001.0416;18085 R001.0387;21622 R001.043\
    1;21644 R001.0388;21802 R001.0417;21860 R001.0389;18201 R001.0439;18283 R001.0394;22146 R001.0\
    420;22236 R001.0395;22146 R001.0433;22236 R001.0396;24213 R001.0421;24244 R001.0397;24463 R001\
    .0446;24489 R001.0402;24628 R001.0424;24655 R001.0403;24697 R001.0435;24742 R001.0404;24787 R0\
    01.0425;24842 R001.0405;24857 R001.0441;24874 R001.0410;24917 R001.0428;24972 R001.0411;24917 \
    R001.0437;24972 R001.0412;25009 R001.0429;25047 R001.0413"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04701 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-562177) 67108864, degreeTerms% "04701 1;04703 \
    -1;16674 -1;16774 -1;21622 -1;21644 -1;17976 -1;18085 -1;21802 -1;21860 -1;18201 -1;18283 -1;2\
    2146 -2;22236 -2;24213 -1;24244 -1;24463 -1;24489 -1;24697 -1;24742 -1;24628 -1;24655 -1;2478\
    7 -1;24842 -1;24857 -1;24874 -1;24917 -2;24972 -2;25009 -1;25047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04703 R001.0445;16674 R001.0438;16774 R001.0386;17976 R001.0416;18085 R001.0387;21622 R001.043\
    1;21644 R001.0388;21802 R001.0417;21860 R001.0389;18201 R001.0439;18283 R001.0394;22146 R001.0\
    420;22236 R001.0395;22146 R001.0433;22236 R001.0396;24213 R001.0421;24244 R001.0397;24463 R001\
    .0446;24489 R001.0402;24628 R001.0424;24655 R001.0403;24697 R001.0435;24742 R001.0404;24787 R0\
    01.0425;24842 R001.0405;24857 R001.0441;24874 R001.0410;24917 R001.0428;24972 R001.0411;24917 \
    R001.0437;24972 R001.0412;25009 R001.0429;25047 R001.0413"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03872


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04701 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-419491) 8388608, degreeTerms% "04701 1;0470\
    2 -1;17920 -1;21754 -1;18058 -2;21825 -2;18832 -1;22486 -1;24463 -2;24489 -2;24628 -2;2465\
    5 -2;24697 -2;24742 -2;24787 -2;24842 -2;24857 -1;24874 -1;24917 -2;24972 -2;25009 -1;2504\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04702 R001.0445;17920 R001.0444;21754 R001.0398;18058 R001.0422;21825 R001.0399;18058 R001.043\
    4;21825 R001.0400;18832 R001.0423;22486 R001.0401;24463 R001.0446;24489 R001.0402;24628 R001.0\
    424;24655 R001.0403;24697 R001.0435;24742 R001.0404;24787 R001.0425;24842 R001.0405;24463 R001\
    .0443;24489 R001.0406;24697 R001.0426;24742 R001.0407;24628 R001.0436;24655 R001.0408;24787 R0\
    01.0427;24842 R001.0409;24857 R001.0441;24874 R001.0410;24917 R001.0428;24972 R001.0411;24917 \
    R001.0437;24972 R001.0412;25009 R001.0429;25047 R001.0413"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00057 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3270317) 33554432, degreeTerms% "00057 1;00063 \
    -1;00153 -1;00354 -1;00349 -1;00624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00063 P001.0442;00153 P001.0448;00349 P001.0445;00354 P001.0449;00624 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00057 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1245289) 67108864, degreeTerms% "00057 1;00058 \
    -1;00206 -1;00354 -1;00503 -1;00624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00058 P001.0442;00206 P001.0450;00354 P001.0449;00503 P001.0446;00624 P001.0447"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00057 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3669041) 33554432, degreeTerms% "00057 1;00060 \
    -1;00201 -1;00349 -1;00503 -1;00624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00060 P001.0442;00201 P001.0444;00349 P001.0445;00503 P001.0446;00624 P001.0447"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00142 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2229897) 33554432, degreeTerms% "00142 1;00154 \
    -1;00742 -1;00915 -1;00962 -1;01565 -1;00908 -1;01545 -1;01561 -1;01795 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00154 P001.0448;00742 P001.0584;00908 P001.0585;00915 P001.0586;01545 P001.0587;00962 P001.058\
    8;01561 P001.0589;01565 P001.0590;01795 P001.0591"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00142 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (3639157) 67108864, degreeTerms% "00142 1;00145 -\
    1;00776 -1;00915 -1;01317 -1;01565 -1;01297 -1;01545 -1;01714 -1;01795 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00145 P001.0448;00776 P001.0598;00915 P001.0586;01297 P001.0597;01545 P001.0587;01317 P001.059\
    4;01565 P001.0590;01714 P001.0595;01795 P001.0591"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00142 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (2030273) 33554432, degreeTerms% "00142 1;00143 -\
    1;00831 -1;00962 -1;01317 -1;01565 -1;01313 -1;01561 -1;01714 -1;01795 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00143 P001.0448;00831 P001.0592;00962 P001.0588;01313 P001.0593;01561 P001.0589;01317 P001.059\
    4;01565 P001.0590;01714 P001.0595;01795 P001.0591"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00142 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (2332553) 67108864, degreeTerms% "00142 1;00148 -\
    1;00769 -1;00908 -1;01297 -1;01545 -1;01313 -1;01561 -1;01714 -1;01795 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00148 P001.0448;00769 P001.0596;00908 P001.0585;01297 P001.0597;01545 P001.0587;01313 P001.059\
    3;01561 P001.0589;01714 P001.0595;01795 P001.0591"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00824 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (3869291) 67108864, degreeTerms% "00824 1;00835 -\
    1;03819 -1;04799 -1;04031 -1;05314 -1;04105 -1;05590 -1;04603 -1;06517 -1;04796 -1;07163 -1;05\
    312 -1;07536 -1;05589 -1;07686 -1;06516 -1;08049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00835 P001.0452;03819 P001.0501;04031 P001.0502;04105 P001.0503;04603 P001.0504;04796 P001.048\
    6;05312 P001.0488;05589 P001.0490;06516 P001.0492;04799 P001.0505;05314 P001.0506;05590 P001.0\
    507;06517 P001.0508;07163 P001.0494;07536 P001.0496;07686 P001.0498;08049 P001.0500"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00824 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-325791) 16777216, degreeTerms% "00824 1;00825 -\
    1;04711 -1;04799 -1;05022 -1;05314 -1;05424 -1;05590 -1;06265 -1;06517 -1;07045 -1;07163 -1;07\
    446 -1;07536 -1;07602 -1;07686 -1;07849 -1;08049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00825 P001.0452;04711 P004.1525;04799 P001.0505;05022 P001.0511;05314 P001.0506;05424 P001.051\
    4;05590 P001.0507;06265 P001.0512;06517 P001.0508;07045 P001.0493;07163 P001.0494;07446 P001.0\
    495;07536 P001.0496;07602 P001.0497;07686 P001.0498;07849 P001.0499;08049 P001.0500"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00824 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1244057) 33554432, degreeTerms% "00824 1;0\
    0831 -1;03889 -1;04031 -1;05022 -1;05314 -1;04521 -1;04603 -1;06265 -1;06517 -1;05020 -1;0\
    5312 -1;07446 -1;07536 -1;06264 -1;06516 -1;07849 -1;08049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00831 P001.0452;03889 P001.0509;04031 P001.0502;04521 P001.0510;04603 P001.0504;05020 P001.048\
    7;05312 P001.0488;06264 P001.0491;06516 P001.0492;05022 P001.0511;05314 P001.0506;06265 P001.0\
    512;06517 P001.0508;07446 P001.0495;07536 P001.0496;07849 P001.0499;08049 P001.0500"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00824 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (3109371) 67108864, degreeTerms% "00824 1;00828 \
    -1;03930 -1;04105 -1;05424 -1;05590 -1;04521 -1;04603 -1;06265 -1;06517 -1;05422 -1;05589 -1;0\
    7602 -1;07686 -1;06264 -1;06516 -1;07849 -1;08049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00828 P001.0452;03930 P001.0513;04105 P001.0503;04521 P001.0510;04603 P001.0504;05422 P001.048\
    9;05589 P001.0490;06264 P001.0491;06516 P001.0492;05424 P001.0514;05590 P001.0507;06265 P001.0\
    512;06517 P001.0508;07602 P001.0497;07686 P001.0498;07849 P001.0499;08049 P001.0500"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00824 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-6866941) 67108864, degreeTerms% "00824 1;0\
    0826 -1;04707 -1;04796 -1;07045 -1;07163 -1;05020 -1;05312 -1;07446 -1;07536 -1;05422 -1;0\
    5589 -1;07602 -1;07686 -1;06264 -1;06516 -1;07849 -1;08049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00826 P001.0452;04707 P001.0485;04796 P001.0486;05020 P001.0487;05312 P001.0488;05422 P001.048\
    9;05589 P001.0490;06264 P001.0491;06516 P001.0492;07045 P001.0493;07163 P001.0494;07446 P001.0\
    495;07536 P001.0496;07602 P001.0497;07686 P001.0498;07849 P001.0499;08049 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00200 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (3197829) 33554432, degreeTerms% "00200 1;00210 \
    -1;00780 -1;01156 -1;01324 -1;02080 -1;01874 -1;02117 -1;02656 -1;03044 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00210 P001.0464;00780 P001.0452;01156 P001.0453;01324 P001.0454;02080 P001.0455;01874 P001.045\
    6;02117 P001.0457;02656 P001.0458;03044 P001.0459"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00200 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-4353093) 67108864, degreeTerms% "00200 1;0020\
    6 -1;00793 -1;01156 -1;01859 -1;02080 -1;01336 -1;02117 -1;02699 -1;03044 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00206 P001.0464;00793 P001.0465;01156 P001.0453;01859 P001.0461;02080 P001.0455;01336 P001.046\
    6;02117 P001.0457;02699 P001.0463;03044 P001.0459"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00200 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1922205) 33554432, degreeTerms% "00200 1;0020\
    3 -1;01033 -1;01324 -1;01859 -1;02080 -1;02535 -1;02656 -1;02699 -1;03044 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00203 P001.0464;01033 P001.0460;01324 P001.0454;01859 P001.0461;02080 P001.0455;02535 P001.046\
    7;02656 P001.0458;02699 P001.0463;03044 P001.0459"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03888


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00200 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (5223205) 67108864, degreeTerms% "00200 1;00201 -\
    1;01043 -1;01874 -1;01336 -1;02117 -1;02535 -1;02656 -1;02699 -1;03044 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00201 P001.0464;01043 P001.0468;01874 P001.0456;01336 P001.0466;02117 P001.0457;02535 P001.046\
    7;02656 P001.0458;02699 P001.0463;03044 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00766 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (916387) 67108864, degreeTerms% "00766 1;0078\
    1 -1;03801 -1;03980 -1;04767 -1;05237 -1;04080 -1;04572 -1;05555 -1;06475 -1;04758 -1;0522\
    8 -1;07136 -1;07504 -1;05547 -1;06467 -1;07655 -1;08029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00781 P001.0452;03801 P004.1366;03980 P001.0502;04080 P001.0503;04572 P001.0504;04758 P001.048\
    6;05228 P001.0488;05547 P001.0490;06467 P001.0492;04767 R001.0380;05237 P001.0506;05555 P001.0\
    507;06475 P001.0508;07136 P001.0494;07504 P001.0496;07655 P001.0498;08029 P001.0500"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00766 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-964581) 16777216, degreeTerms% "00766 1;00776 -\
    1;03877 -1;03980 -1;05004 -1;05237 -1;04498 -1;04572 -1;06223 -1;06475 -1;04995 -1;05228 -1;07\
    414 -1;07504 -1;06215 -1;06467 -1;07829 -1;08029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00776 P001.0452;03877 P001.0509;03980 P001.0502;04498 P001.0510;04572 P001.0504;04995 P001.048\
    7;05228 P001.0488;06215 P001.0491;06467 P001.0492;05004 P001.0511;05237 P001.0506;06223 P001.0\
    512;06475 P001.0508;07414 P001.0495;07504 P001.0496;07829 P001.0499;08029 P001.0500"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00766 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2194565) 67108864, degreeTerms% "00766 1;00767 \
    -1;04710 -1;04767 -1;05004 -1;05237 -1;05423 -1;05555 -1;06223 -1;06475 -1;07018 -1;07136 -1;0\
    7414 -1;07504 -1;07571 -1;07655 -1;07829 -1;08029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00767 P001.0452;04710 P001.0515;04767 R001.0380;05004 P001.0511;05237 P001.0506;05423 P004.130\
    3;05555 P001.0507;06223 P001.0512;06475 P001.0508;07018 P001.0493;07136 P001.0494;07414 P001.0\
    495;07504 P001.0496;07571 P001.0497;07655 P001.0498;07829 P001.0499;08029 P001.0500"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00766 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1324339) 33554432, degreeTerms% "00766 1;00772 -\
    1;03904 -1;04080 -1;04498 -1;04572 -1;05423 -1;05555 -1;06223 -1;06475 -1;05417 -1;05547 -1;06\
    215 -1;06467 -1;07571 -1;07655 -1;07829 -1;08029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00772 P001.0452;03904 P001.0513;04080 P001.0503;04498 P001.0510;04572 P001.0504;05417 P001.048\
    9;05547 P001.0490;06215 P001.0491;06467 P001.0492;05423 P004.1303;05555 P001.0507;06223 P001.0\
    512;06475 P001.0508;07571 P001.0497;07655 P001.0498;07829 P001.0499;08029 P001.0500"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00766 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-6005905) 67108864, degreeTerms% "00766 1;00769 \
    -1;04702 -1;04758 -1;04995 -1;05228 -1;07018 -1;07136 -1;07414 -1;07504 -1;05417 -1;05547 -1;0\
    6215 -1;06467 -1;07571 -1;07655 -1;07829 -1;08029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00769 P001.0452;04702 P001.0522;04758 P001.0486;04995 P001.0487;05228 P001.0488;05417 P001.048\
    9;05547 P001.0490;06215 P001.0491;06467 P001.0492;07018 P001.0493;07136 P001.0494;07414 P001.0\
    495;07504 P001.0496;07571 P001.0497;07655 P001.0498;07829 P001.0499;08029 P001.0500"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04706 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-5849967) 67108864, degreeTerms% "04706 1;04\
    712 -1;16178 -1;16697 -1;16703 -1;17945 -1;16775 -1;18086 -1;21645 -1;21861 -1;16780 -1;21\
    651 -1;18099 -1;21876 -1;18284 -1;22237 -1;22244 -1;24245 -1;21756 -1;21828 -1;21846 -1;22\
    490 -1;24490 -1;24656 -1;24743 -1;24843 -1;24496 -1;24747 -1;24663 -1;24847 -1;24875 -1;24\
    973 -1;24977 -1;25048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04712 R001.0381;16178 R001.0382;16697 R001.0383;16703 R001.0384;17945 R001.0385;16775 R001.038\
    6;18086 R001.0387;21645 R001.0388;21861 R001.0389;16780 R001.0390;21651 R001.0391;18099 R001.0\
    392;21876 R001.0393;18284 R001.0394;22237 R001.0395;22244 R001.0396;24245 R001.0397;21756 R001\
    .0398;21828 R001.0399;21846 R001.0400;22490 R001.0401;24490 R001.0402;24656 R001.0403;24743 R0\
    01.0404;24843 R001.0405;24496 R001.0406;24747 R001.0407;24663 R001.0408;24847 R001.0409;24875 \
    R001.0410;24973 R001.0411;24977 R001.0412;25048 R001.0413"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04706 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1335849) 33554432, degreeTerms% "04706 1;04\
    711 -1;16217 -1;16697 -1;16865 -1;17945 -1;17977 -1;18086 -1;21803 -1;21861 -1;21628 -1;21\
    651 -1;21807 -1;21876 -1;22147 -1;22237 -1;24214 -1;24245 -1;18060 -1;21828 -1;18835 -1;22\
    490 -1;24629 -1;24656 -1;24788 -1;24843 -1;24702 -1;24747 -1;24792 -1;24847 -1;24918 -1;24\
    973 -1;25010 -1;25048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04711 R001.0381;16217 R001.0414;16697 R001.0383;16865 R001.0415;17945 R001.0385;17977 R001.041\
    6;18086 R001.0387;21803 R001.0417;21861 R001.0389;21628 R001.0418;21651 R001.0391;21807 R001.0\
    419;21876 R001.0393;22147 R001.0420;22237 R001.0395;24214 R001.0421;24245 R001.0397;18060 R001\
    .0422;21828 R001.0399;18835 R001.0423;22490 R001.0401;24629 R001.0424;24656 R001.0403;24788 R0\
    01.0425;24843 R001.0405;24702 R001.0426;24747 R001.0407;24792 R001.0427;24847 R001.0409;24918 \
    R001.0428;24973 R001.0411;25010 R001.0429;25048 R001.0413"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04706 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (44129) 8388608, degreeTerms% "04706 1;04710 \
    -1;16225 -1;16703 -1;16865 -1;17945 -1;21623 -1;21645 -1;21803 -1;21861 -1;17980 -1;18099 \
    -1;21807 -1;21876 -1;22154 -1;22244 -1;24214 -1;24245 -1;18075 -1;21846 -1;18835 -1;22490 \
    -1;24698 -1;24743 -1;24788 -1;24843 -1;24636 -1;24663 -1;24792 -1;24847 -1;24922 -1;24977 \
    -1;25010 -1;25048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04710 R001.0381;16225 R001.0430;16703 R001.0384;16865 R001.0415;17945 R001.0385;21623 R001.043\
    1;21645 R001.0388;21803 R001.0417;21861 R001.0389;17980 R001.0432;18099 R001.0392;21807 R001.0\
    419;21876 R001.0393;22154 R001.0433;22244 R001.0396;24214 R001.0421;24245 R001.0397;18075 R001\
    .0434;21846 R001.0400;18835 R001.0423;22490 R001.0401;24698 R001.0435;24743 R001.0404;24788 R0\
    01.0425;24843 R001.0405;24636 R001.0436;24663 R001.0408;24792 R001.0427;24847 R001.0409;24922 \
    R001.0437;24977 R001.0412;25010 R001.0429;25048 R001.0413"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04706 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4847859) 67108864, degreeTerms% "04706 1;04\
    709 -1;16675 -1;16775 -1;17977 -1;18086 -1;21623 -1;21645 -1;21803 -1;21861 -1;18202 -1;18\
    284 -1;22147 -1;22237 -1;22154 -1;22244 -1;24214 -1;24245 -1;24463 -1;24490 -1;24629 -1;24\
    656 -1;24698 -1;24743 -1;24788 -1;24843 -1;24858 -1;24875 -1;24918 -1;24973 -1;24922 -1;24\
    977 -1;25010 -1;25048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04709 R001.0381;16675 R001.0438;16775 R001.0386;17977 R001.0416;18086 R001.0387;21623 R001.043\
    1;21645 R001.0388;21803 R001.0417;21861 R001.0389;18202 R001.0439;18284 R001.0394;22147 R001.0\
    420;22237 R001.0395;22154 R001.0433;22244 R001.0396;24214 R001.0421;24245 R001.0397;24463 R001\
    .0440;24490 R001.0402;24629 R001.0424;24656 R001.0403;24698 R001.0435;24743 R001.0404;24788 R0\
    01.0425;24843 R001.0405;24858 R001.0441;24875 R001.0410;24918 R001.0428;24973 R001.0411;24922 \
    R001.0437;24977 R001.0412;25010 R001.0429;25048 R001.0413"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04706 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (7834951) 67108864, degreeTerms% "04706 1;04\
    708 -1;16680 -1;16780 -1;21628 -1;21651 -1;17980 -1;18099 -1;21807 -1;21876 -1;18202 -1;18\
    284 -1;22147 -1;22237 -1;22154 -1;22244 -1;24214 -1;24245 -1;24468 -1;24496 -1;24702 -1;24\
    747 -1;24636 -1;24663 -1;24792 -1;24847 -1;24858 -1;24875 -1;24918 -1;24973 -1;24922 -1;24\
    977 -1;25010 -1;25048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04708 R001.0381;16680 R001.0442;16780 R001.0390;21628 R001.0418;21651 R001.0391;17980 R001.043\
    2;18099 R001.0392;21807 R001.0419;21876 R001.0393;18202 R001.0439;18284 R001.0394;22147 R001.0\
    420;22237 R001.0395;22154 R001.0433;22244 R001.0396;24214 R001.0421;24245 R001.0397;24468 R001\
    .0447;24496 R001.0406;24702 R001.0426;24747 R001.0407;24636 R001.0436;24663 R001.0408;24792 R0\
    01.0427;24847 R001.0409;24858 R001.0441;24875 R001.0410;24918 R001.0428;24973 R001.0411;24922 \
    R001.0437;24977 R001.0412;25010 R001.0429;25048 R001.0413"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04706 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (555021) 33554432, degreeTerms% "04706 1;04707 -\
    1;17920 -1;21756 -1;18060 -1;21828 -1;18075 -1;21846 -1;18835 -1;22490 -1;24463 -1;24490 -1;24\
    629 -1;24656 -1;24698 -1;24743 -1;24788 -1;24843 -1;24468 -1;24496 -1;24702 -1;24747 -1;24636 \
    -1;24663 -1;24792 -1;24847 -1;24858 -1;24875 -1;24918 -1;24973 -1;24922 -1;24977 -1;25010 -1;2\
    5048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04707 R001.0381;17920 R001.0448;21756 R001.0398;18060 R001.0422;21828 R001.0399;18075 R001.043\
    4;21846 R001.0400;18835 R001.0423;22490 R001.0401;24463 R001.0440;24490 R001.0402;24629 R001.0\
    424;24656 R001.0403;24698 R001.0435;24743 R001.0404;24788 R001.0425;24843 R001.0405;24468 R001\
    .0447;24496 R001.0406;24702 R001.0426;24747 R001.0407;24636 R001.0436;24663 R001.0408;24792 R0\
    01.0427;24847 R001.0409;24858 R001.0441;24875 R001.0410;24918 R001.0428;24973 R001.0411;24922 \
    R001.0437;24977 R001.0412;25010 R001.0429;25048 R001.0413"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00049 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-764217) 16777216, degreeTerms% "00049 1;00050 \
    -1;00196 -1;00344 -1;00491 -1;00612 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00050 P001.0442;00196 P001.0450;00344 P001.0449;00491 P001.0446;00612 P001.0447"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00049 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (162209) 4194304, degreeTerms% "00049 1;0005\
    8 -1;00144 -1;00344 -1;00330 -1;00612 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00058 P001.0442;00144 P001.0448;00330 P001.0445;00344 P001.0449;00612 P001.0447"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00049 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-919501) 67108864, degreeTerms% "00049 1;00053 \
    -1;00182 -1;00491 -1;00330 -1;00612 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00053 P001.0442;00182 P001.0444;00330 P001.0445;00491 P001.0446;00612 P001.0447"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00193 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-924141) 67108864, degreeTerms% "00193 1;00198 \
    -1;00798 -1;01153 -1;01857 -1;02077 -1;01346 -1;02123 -1;02712 -1;03042 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00198 P001.0464;00798 P002.0641;01153 P001.0453;01857 P002.0640;02077 P001.0455;01346 P001.046\
    6;02123 P001.0457;02712 P001.0463;03042 P001.0459"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03888
end
end

/- ENReplay.Batches.Degree.B0061 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03904


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00193 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (260319) 33554432, degreeTerms% "00193 1;0020\
    8 -1;00778 -1;01153 -1;01322 -1;02077 -1;01880 -1;02123 -1;02649 -1;03042 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00208 P001.0464;00778 P001.0452;01153 P001.0453;01322 P001.0454;02077 P001.0455;01880 P001.045\
    6;02123 P001.0457;02649 P001.0458;03042 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00193 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1535331) 67108864, degreeTerms% "00193 1;00195 \
    -1;01031 -1;01857 -1;01322 -1;02077 -1;02532 -1;02712 -1;02649 -1;03042 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00195 P001.0464;01031 P001.0460;01322 P001.0454;01857 P002.0640;02077 P001.0455;02532 P001.046\
    2;02649 P001.0458;02712 P001.0463;03042 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00193 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3311361) 67108864, degreeTerms% "00193 1;00194 \
    -1;01048 -1;01346 -1;01880 -1;02123 -1;02532 -1;02712 -1;02649 -1;03042 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00194 P001.0464;01048 P001.0474;01880 P001.0456;01346 P001.0466;02123 P001.0457;02532 P001.046\
    2;02649 P001.0458;02712 P001.0463;03042 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01024 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2778439) 67108864, degreeTerms% "01024 1;01027 \
    -1;04719 -1;05084 -1;05182 -1;05838 -1;07036 -1;08244 -1;08547 -1;08722 -1;07056 -1;08626 -1;0\
    8330 -1;08897 -1;09791 -1;09991 -1;10040 -1;10188 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01027 P001.0608;04719 P001.0633;05084 P001.0611;05182 P001.0626;05838 P001.0612;07036 P001.063\
    4;08244 P001.0615;08547 P001.0628;08722 P001.0616;07056 P001.0635;08626 P001.0619;08330 P001.0\
    630;08897 P001.0620;09791 P001.0636;09991 P001.0623;10040 P001.0632;10188 P001.0624"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01024 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (69783) 1048576, degreeTerms% "01024 1;01036 -1;0\
    3907 -1;05084 -1;04226 -1;05838 -1;05424 -1;08244 -1;06265 -1;08722 -1;06039 -1;08626 -1;0637\
    0 -1;08897 -1;09543 -1;09991 -1;09716 -1;10188 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01036 P001.0608;03907 P001.0609;04226 P001.0610;05084 P001.0611;05838 P001.0612;05424 P001.061\
    3;06265 P001.0614;08244 P001.0615;08722 P001.0616;06039 P001.0617;06370 P001.0618;08626 P001.0\
    619;08897 P001.0620;09543 P001.0621;09716 P001.0622;09991 P001.0623;10188 P001.0624"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01024 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2113833) 67108864, degreeTerms% "01024 1;01031 \
    -1;03958 -1;05182 -1;04226 -1;05838 -1;05976 -1;08547 -1;06265 -1;08722 -1;05473 -1;08330 -1;0\
    6370 -1;08897 -1;09609 -1;10040 -1;09716 -1;10188 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01031 P001.0608;03958 P001.0625;04226 P001.0610;05182 P001.0626;05838 P001.0612;05976 P001.062\
    7;06265 P001.0614;08547 P001.0628;08722 P001.0616;05473 P001.0629;06370 P001.0618;08330 P001.0\
    630;08897 P001.0620;09609 P002.0642;09716 P001.0622;10040 P001.0632;10188 P001.0624"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01024 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-5105673) 67108864, degreeTerms% "01024 1;01026 \
    -1;04946 -1;07036 -1;05424 -1;08244 -1;05976 -1;08547 -1;06265 -1;08722 -1;09497 -1;09791 -1;0\
    9543 -1;09991 -1;09609 -1;10040 -1;09716 -1;10188 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01026 P001.0608;04946 P001.0637;05424 P001.0613;05976 P001.0627;06265 P001.0614;07036 P001.063\
    4;08244 P001.0615;08547 P001.0628;08722 P001.0616;09497 P002.0643;09543 P001.0621;09609 P002.0\
    642;09716 P001.0622;09791 P001.0636;09991 P001.0623;10040 P001.0632;10188 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01024 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1493411) 67108864, degreeTerms% "01024 1;01025 \
    -1;04965 -1;07056 -1;06039 -1;08626 -1;05473 -1;08330 -1;06370 -1;08897 -1;09497 -1;09791 -1;0\
    9543 -1;09991 -1;09609 -1;10040 -1;09716 -1;10188 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01025 P001.0608;04965 P002.0644;06039 P001.0617;05473 P001.0629;06370 P001.0618;07056 P001.063\
    5;08626 P001.0619;08330 P001.0630;08897 P001.0620;09497 P002.0643;09543 P001.0621;09609 P002.0\
    642;09716 P001.0622;09791 P001.0636;09991 P001.0623;10040 P001.0632;10188 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00190 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (4280773) 67108864, degreeTerms% "00190 1;00196 -\
    1;00797 -1;01151 -1;01345 -1;02122 -1;01855 -1;02075 -1;02711 -1;03040 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00196 P001.0464;00797 P001.0465;01151 P001.0453;01855 P001.0461;02075 P001.0455;01345 P001.046\
    6;02122 P001.0457;02711 P001.0463;03040 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00190 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1450695) 16777216, degreeTerms% "00190 1;00206 \
    -1;00775 -1;01151 -1;01879 -1;02122 -1;01315 -1;02075 -1;02644 -1;03040 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00206 P001.0464;00775 P001.0452;01151 P001.0453;01315 P001.0454;02075 P001.0455;01879 P001.045\
    6;02122 P001.0457;02644 P001.0458;03040 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00190 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (212177) 67108864, degreeTerms% "00190 1;00191 -\
    1;01046 -1;01345 -1;01879 -1;02122 -1;02527 -1;02711 -1;02644 -1;03040 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00191 P001.0464;01046 P001.0474;01879 P001.0456;01345 P001.0466;02122 P001.0457;02527 P001.046\
    7;02644 P001.0458;02711 P001.0463;03040 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00190 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1973289) 67108864, degreeTerms% "00190 1;00193 \
    -1;01024 -1;01855 -1;01315 -1;02075 -1;02527 -1;02711 -1;02644 -1;03040 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00193 P001.0464;01024 P001.0460;01315 P001.0454;01855 P001.0461;02075 P001.0455;02527 P001.046\
    7;02644 P001.0458;02711 P001.0463;03040 P001.0459"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00787 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2558263) 67108864, degreeTerms% "00787 1;0\
    0798 -1;03807 -1;03993 -1;04773 -1;05251 -1;04087 -1;04585 -1;05576 -1;06503 -1;04771 -1;0\
    5249 -1;07150 -1;07523 -1;05575 -1;06502 -1;07673 -1;08036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00798 P001.0452;03807 P004.1366;03993 P001.0502;04087 P001.0503;04585 P001.0504;04771 P001.048\
    6;05249 P001.0488;05575 P001.0490;06502 P001.0492;04773 R001.0380;05251 P001.0506;05576 P001.0\
    507;06503 P001.0508;07150 P001.0494;07523 P001.0496;07673 P001.0498;08036 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00787 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-551443) 67108864, degreeTerms% "00787 1;00794 \
    -1;03879 -1;03993 -1;05005 -1;05251 -1;04504 -1;04585 -1;06251 -1;06503 -1;05003 -1;05249 -1;0\
    7433 -1;07523 -1;06250 -1;06502 -1;07836 -1;08036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00794 P001.0452;03879 P001.0519;03993 P001.0502;04504 P001.0510;04585 P001.0504;05003 P001.052\
    0;05249 P001.0488;06250 P001.0491;06502 P001.0492;05005 P001.0521;05251 P001.0506;06251 P001.0\
    512;06503 P001.0508;07433 P001.0495;07523 P001.0496;07836 P001.0499;08036 P001.0500"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00787 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (4786529) 67108864, degreeTerms% "00787 1;00788 \
    -1;04717 -1;04773 -1;05005 -1;05251 -1;05444 -1;05576 -1;06251 -1;06503 -1;07032 -1;07150 -1;0\
    7433 -1;07523 -1;07589 -1;07673 -1;07836 -1;08036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00788 P001.0452;04717 P001.0515;04773 R001.0380;05005 P001.0521;05251 P001.0506;05444 P004.130\
    3;05576 P001.0507;06251 P001.0512;06503 P001.0508;07032 P001.0493;07150 P001.0494;07433 P001.0\
    495;07523 P001.0496;07589 P001.0497;07673 P001.0498;07836 P001.0499;08036 P001.0500"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00787 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2544021) 67108864, degreeTerms% "00787 1;0\
    0791 -1;03911 -1;04087 -1;04504 -1;04585 -1;05444 -1;05576 -1;06251 -1;06503 -1;05443 -1;0\
    5575 -1;06250 -1;06502 -1;07589 -1;07673 -1;07836 -1;08036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00791 P001.0452;03911 P001.0513;04087 P001.0503;04504 P001.0510;04585 P001.0504;05443 P004.130\
    2;05575 P001.0490;06250 P001.0491;06502 P001.0492;05444 P004.1303;05576 P001.0507;06251 P001.0\
    512;06503 P001.0508;07589 P001.0497;07673 P001.0498;07836 P001.0499;08036 P001.0500"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03920


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00787 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (26333) 524288, degreeTerms% "00787 1;00789 -1;04\
    714 -1;04771 -1;05003 -1;05249 -1;07032 -1;07150 -1;07433 -1;07523 -1;05443 -1;05575 -1;06250 \
    -1;06502 -1;07589 -1;07673 -1;07836 -1;08036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00789 P001.0452;04714 P001.0522;04771 P001.0486;05003 P001.0520;05249 P001.0488;05443 P004.130\
    2;05575 P001.0490;06250 P001.0491;06502 P001.0492;07032 P001.0493;07150 P001.0494;07433 P001.0\
    495;07523 P001.0496;07589 P001.0497;07673 P001.0498;07836 P001.0499;08036 P001.0500"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04713 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1646165) 67108864, degreeTerms% "04713 1;04\
    719 -1;16179 -1;16699 -1;16706 -1;17947 -1;16777 -1;18088 -1;21646 -1;21863 -1;16781 -1;21\
    654 -1;18103 -1;21881 -1;18288 -1;22242 -1;22246 -1;24250 -1;21753 -1;21824 -1;21844 -1;22\
    485 -1;24494 -1;24660 -1;24744 -1;24844 -1;24499 -1;24749 -1;24667 -1;24849 -1;24880 -1;24\
    974 -1;24979 -1;25049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04719 R001.0381;16179 R001.0382;16699 R001.0383;16706 R001.0384;17947 R001.0385;16777 R001.038\
    6;18088 R001.0387;21646 R001.0388;21863 R001.0389;16781 R001.0390;21654 R001.0391;18103 R001.0\
    392;21881 R001.0393;18288 R001.0394;22242 R001.0395;22246 R001.0396;24250 R001.0397;21753 R001\
    .0398;21824 R001.0399;21844 R001.0400;22485 R001.0401;24494 R001.0402;24660 R001.0403;24744 R0\
    01.0404;24844 R001.0405;24499 R001.0406;24749 R001.0407;24667 R001.0408;24849 R001.0409;24880 \
    R001.0410;24974 R001.0411;24979 R001.0412;25049 R001.0413"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04713 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-9116121) 67108864, degreeTerms% "04713 1;04\
    718 -1;16215 -1;16699 -1;16861 -1;17947 -1;17977 -1;18088 -1;21803 -1;21863 -1;21630 -1;21\
    654 -1;21812 -1;21881 -1;22152 -1;22242 -1;24219 -1;24250 -1;18057 -1;21824 -1;18831 -1;22\
    485 -1;24633 -1;24660 -1;24789 -1;24844 -1;24704 -1;24749 -1;24794 -1;24849 -1;24919 -1;24\
    974 -1;25011 -1;25049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04718 R001.0381;16215 R001.0414;16699 R001.0383;16861 R001.0415;17947 R001.0385;17977 R001.044\
    9;18088 R001.0387;21803 R001.0450;21863 R001.0389;21630 R001.0418;21654 R001.0391;21812 R001.0\
    419;21881 R001.0393;22152 R001.0420;22242 R001.0395;24219 R001.0421;24250 R001.0397;18057 R001\
    .0422;21824 R001.0399;18831 R001.0423;22485 R001.0401;24633 R001.0424;24660 R001.0403;24789 R0\
    01.0425;24844 R001.0405;24704 R001.0426;24749 R001.0407;24794 R001.0427;24849 R001.0409;24919 \
    R001.0428;24974 R001.0411;25011 R001.0429;25049 R001.0413"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04713 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-7088475) 67108864, degreeTerms% "04713 1;04\
    717 -1;16226 -1;16706 -1;16861 -1;17947 -1;21624 -1;21646 -1;21803 -1;21863 -1;17984 -1;18\
    103 -1;21812 -1;21881 -1;22156 -1;22246 -1;24219 -1;24250 -1;18074 -1;21844 -1;18831 -1;22\
    485 -1;24699 -1;24744 -1;24789 -1;24844 -1;24640 -1;24667 -1;24794 -1;24849 -1;24924 -1;24\
    979 -1;25011 -1;25049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04717 R001.0381;16226 R001.0430;16706 R001.0384;16861 R001.0415;17947 R001.0385;21624 R001.043\
    1;21646 R001.0388;21803 R001.0450;21863 R001.0389;17984 R001.0432;18103 R001.0392;21812 R001.0\
    419;21881 R001.0393;22156 R001.0433;22246 R001.0396;24219 R001.0421;24250 R001.0397;18074 R001\
    .0434;21844 R001.0400;18831 R001.0423;22485 R001.0401;24699 R001.0435;24744 R001.0404;24789 R0\
    01.0425;24844 R001.0405;24640 R001.0436;24667 R001.0408;24794 R001.0427;24849 R001.0409;24924 \
    R001.0437;24979 R001.0412;25011 R001.0429;25049 R001.0413"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04713 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (222105) 8388608, degreeTerms% "04713 1;0471\
    6 -1;16678 -1;16777 -1;17977 -1;18088 -1;21624 -1;21646 -1;21803 -1;21863 -1;18206 -1;1828\
    8 -1;22152 -1;22242 -1;22156 -1;22246 -1;24219 -1;24250 -1;24466 -1;24494 -1;24633 -1;2466\
    0 -1;24699 -1;24744 -1;24789 -1;24844 -1;24863 -1;24880 -1;24919 -1;24974 -1;24924 -1;2497\
    9 -1;25011 -1;25049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04716 R001.0381;16678 R001.0438;16777 R001.0386;17977 R001.0449;18088 R001.0387;21624 R001.043\
    1;21646 R001.0388;21803 R001.0450;21863 R001.0389;18206 R001.0439;18288 R001.0394;22152 R001.0\
    420;22242 R001.0395;22156 R001.0433;22246 R001.0396;24219 R001.0421;24250 R001.0397;24466 R001\
    .0440;24494 R001.0402;24633 R001.0424;24660 R001.0403;24699 R001.0435;24744 R001.0404;24789 R0\
    01.0425;24844 R001.0405;24863 R001.0441;24880 R001.0410;24919 R001.0428;24974 R001.0411;24924 \
    R001.0437;24979 R001.0412;25011 R001.0429;25049 R001.0413"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04713 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (3595589) 33554432, degreeTerms% "04713 1;04715 -\
    1;16681 -1;16781 -1;21630 -1;21654 -1;17984 -1;18103 -1;21812 -1;21881 -1;18206 -1;18288 -1;22\
    152 -1;22242 -1;22156 -1;22246 -1;24219 -1;24250 -1;24471 -1;24499 -1;24704 -1;24749 -1;24640 \
    -1;24667 -1;24794 -1;24849 -1;24863 -1;24880 -1;24919 -1;24974 -1;24924 -1;24979 -1;25011 -1;2\
    5049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04715 R001.0381;16681 R001.0442;16781 R001.0390;21630 R001.0418;21654 R001.0391;17984 R001.043\
    2;18103 R001.0392;21812 R001.0419;21881 R001.0393;18206 R001.0439;18288 R001.0394;22152 R001.0\
    420;22242 R001.0395;22156 R001.0433;22246 R001.0396;24219 R001.0421;24250 R001.0397;24471 R001\
    .0443;24499 R001.0406;24704 R001.0426;24749 R001.0407;24640 R001.0436;24667 R001.0408;24794 R0\
    01.0427;24849 R001.0409;24863 R001.0441;24880 R001.0410;24919 R001.0428;24974 R001.0411;24924 \
    R001.0437;24979 R001.0412;25011 R001.0429;25049 R001.0413"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04713 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (3933543) 67108864, degreeTerms% "04713 1;04714 -\
    1;17919 -1;21753 -1;18057 -1;21824 -1;18074 -1;21844 -1;18831 -1;22485 -1;24466 -1;24494 -1;24\
    633 -1;24660 -1;24699 -1;24744 -1;24789 -1;24844 -1;24471 -1;24499 -1;24704 -1;24749 -1;24640 \
    -1;24667 -1;24794 -1;24849 -1;24863 -1;24880 -1;24919 -1;24974 -1;24924 -1;24979 -1;25011 -1;2\
    5049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04714 R001.0381;17919 R001.0444;21753 R001.0398;18057 R001.0422;21824 R001.0399;18074 R001.043\
    4;21844 R001.0400;18831 R001.0423;22485 R001.0401;24466 R001.0440;24494 R001.0402;24633 R001.0\
    424;24660 R001.0403;24699 R001.0435;24744 R001.0404;24789 R001.0425;24844 R001.0405;24471 R001\
    .0443;24499 R001.0406;24704 R001.0426;24749 R001.0407;24640 R001.0436;24667 R001.0408;24794 R0\
    01.0427;24849 R001.0409;24863 R001.0441;24880 R001.0410;24919 R001.0428;24974 R001.0411;24924 \
    R001.0437;24979 R001.0412;25011 R001.0429;25049 R001.0413"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00259 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1807633) 16777216, degreeTerms% "00259 1;00264 -\
    1;00856 -1;01930 -1;01268 -1;02193 -1;01404 -1;02767 -1;02197 -1;03082 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00264 P001.0464;00856 P001.0465;01268 P001.0453;01930 P001.0461;02193 P001.0455;01404 P001.046\
    6;02197 P001.0457;02767 P001.0463;03082 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00259 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (580161) 8388608, degreeTerms% "00259 1;00261 -1;\
    01070 -1;01930 -1;01401 -1;02193 -1;02549 -1;02767 -1;02759 -1;03082 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00261 P001.0464;01070 P001.0475;01401 P001.0454;01930 P001.0461;02193 P001.0455;02549 P001.047\
    3;02759 P001.0458;02767 P001.0463;03082 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00259 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (7039381) 67108864, degreeTerms% "00259 1;00267 -\
    1;00852 -1;01268 -1;01401 -1;02193 -1;01933 -1;02197 -1;02759 -1;03082 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00267 P001.0451;00852 P001.0452;01268 P001.0453;01401 P001.0454;02193 P001.0455;01933 P001.045\
    6;02197 P001.0457;02759 P001.0458;03082 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00259 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1012155) 33554432, degreeTerms% "00259 1;0026\
    0 -1;01064 -1;01404 -1;02549 -1;02767 -1;01933 -1;02197 -1;02759 -1;03082 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00260 P001.0464;01064 P001.0474;01933 P001.0456;01404 P001.0466;02197 P001.0457;02549 P001.047\
    3;02759 P001.0458;02767 P001.0463;03082 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01058 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-8685843) 67108864, degreeTerms% "01058 1;0\
    1061 -1;04726 -1;05098 -1;05154 -1;05854 -1;07030 -1;08272 -1;08566 -1;08757 -1;07070 -1;0\
    8585 -1;08289 -1;08792 -1;09780 -1;10005 -1;10019 -1;10200 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01061 P001.0608;04726 P001.0633;05098 P001.0611;05154 P001.0626;05854 P001.0612;07030 P001.063\
    4;08272 P001.0615;08566 P001.0628;08757 P001.0616;07070 P001.0635;08585 P001.0619;08289 P001.0\
    630;08792 P001.0620;09780 P001.0636;10005 P001.0623;10019 P001.0632;10200 P001.0624"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01058 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-310347) 8388608, degreeTerms% "01058 1;01070 -\
    1;03919 -1;05098 -1;04242 -1;05854 -1;05431 -1;08272 -1;06279 -1;08757 -1;06014 -1;08585 -1;06\
    321 -1;08792 -1;09562 -1;10005 -1;09728 -1;10200 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01070 P001.0608;03919 P001.0609;04242 P001.0610;05098 P001.0611;05854 P001.0612;05431 P001.061\
    3;06279 P001.0614;08272 P001.0615;08757 P001.0616;06014 P001.0617;06321 P001.0618;08585 P001.0\
    619;08792 P001.0620;09562 P001.0621;09728 P001.0622;10005 P001.0623;10200 P001.0624"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01058 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2127905) 67108864, degreeTerms% "01058 1;0\
    1065 -1;03939 -1;05154 -1;04242 -1;05854 -1;05982 -1;08566 -1;06279 -1;08757 -1;05461 -1;0\
    8289 -1;06321 -1;08792 -1;09595 -1;10019 -1;09728 -1;10200 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01065 P001.0608;03939 P001.0625;04242 P001.0610;05154 P001.0626;05854 P001.0612;05982 P001.062\
    7;06279 P001.0614;08566 P001.0628;08757 P001.0616;05461 P001.0629;06321 P001.0618;08289 P001.0\
    630;08792 P001.0620;09595 P002.0642;09728 P001.0622;10019 P001.0632;10200 P001.0624"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01058 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-5645811) 67108864, degreeTerms% "01058 1;0\
    1060 -1;04952 -1;07030 -1;05431 -1;08272 -1;05982 -1;08566 -1;06279 -1;08757 -1;09505 -1;0\
    9780 -1;09562 -1;10005 -1;09595 -1;10019 -1;09728 -1;10200 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01060 P001.0608;04952 P001.0637;05431 P001.0613;05982 P001.0627;06279 P001.0614;07030 P001.063\
    4;08272 P001.0615;08566 P001.0628;08757 P001.0616;09505 R001.0451;09562 P001.0621;09595 P002.0\
    642;09728 P001.0622;09780 P001.0636;10005 P001.0623;10019 P001.0632;10200 P001.0624"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01058 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-6319507) 67108864, degreeTerms% "01058 1;0\
    1059 -1;04982 -1;07070 -1;06014 -1;08585 -1;05461 -1;08289 -1;06321 -1;08792 -1;09505 -1;0\
    9780 -1;09562 -1;10005 -1;09595 -1;10019 -1;09728 -1;10200 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01059 P001.0608;04982 P001.0639;06014 P001.0617;05461 P001.0629;06321 P001.0618;07070 P001.063\
    5;08585 P001.0619;08289 P001.0630;08792 P001.0620;09505 R001.0451;09562 P001.0621;09595 P002.0\
    642;09728 P001.0622;09780 P001.0636;10005 P001.0623;10019 P001.0632;10200 P001.0624"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03936


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00842 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5910291) 67108864, degreeTerms% "00842 1;00856 \
    -1;03825 -1;04806 -1;04045 -1;05328 -1;04111 -1;05611 -1;04615 -1;06545 -1;04823 -1;07184 -1;0\
    5354 -1;07554 -1;05638 -1;07702 -1;06579 -1;08056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00856 P001.0452;03825 P001.0501;04045 P001.0502;04111 P001.0503;04615 P001.0504;04806 P001.048\
    6;05328 P001.0488;05611 P001.0490;06545 P001.0492;04823 P001.0505;05354 P001.0506;05638 P001.0\
    507;06579 P001.0508;07184 P001.0494;07554 P001.0496;07702 P001.0498;08056 P001.0500"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00842 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2938405) 16777216, degreeTerms% "00842 1;00844 \
    -1;04725 -1;04806 -1;05033 -1;05328 -1;05438 -1;05611 -1;06293 -1;06545 -1;07066 -1;07184 -1;0\
    7464 -1;07554 -1;07618 -1;07702 -1;07856 -1;08056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00844 P001.0452;04725 P001.0485;04806 P001.0486;05033 P001.0487;05328 P001.0488;05438 P001.048\
    9;05611 P001.0490;06293 P001.0491;06545 P001.0492;07066 P001.0493;07184 P001.0494;07464 P001.0\
    495;07554 P001.0496;07618 P001.0497;07702 P001.0498;07856 P001.0499;08056 P001.0500"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00842 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (901561) 33554432, degreeTerms% "00842 1;0085\
    1 -1;03895 -1;04045 -1;05033 -1;05328 -1;04527 -1;04615 -1;06293 -1;06545 -1;05052 -1;0535\
    4 -1;07464 -1;07554 -1;06327 -1;06579 -1;07856 -1;08056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00851 P001.0452;03895 P001.0509;04045 P001.0502;04527 P001.0510;04615 P001.0504;05033 P001.048\
    7;05328 P001.0488;06293 P001.0491;06545 P001.0492;05052 P001.0511;05354 P001.0506;06327 P001.0\
    512;06579 P001.0508;07464 P001.0495;07554 P001.0496;07856 P001.0499;08056 P001.0500"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00842 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4362233) 67108864, degreeTerms% "00842 1;00847 \
    -1;03937 -1;04111 -1;05438 -1;05611 -1;04527 -1;04615 -1;06293 -1;06545 -1;05460 -1;05638 -1;0\
    7618 -1;07702 -1;06327 -1;06579 -1;07856 -1;08056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00847 P001.0452;03937 P001.0513;04111 P001.0503;04527 P001.0510;04615 P001.0504;05438 P001.048\
    9;05611 P001.0490;06293 P001.0491;06545 P001.0492;05460 P001.0514;05638 P001.0507;06327 P001.0\
    512;06579 P001.0508;07618 P001.0497;07702 P001.0498;07856 P001.0499;08056 P001.0500"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00842 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-17125371) 67108864, degreeTerms% "00842 1;0\
    0843 -1;04733 -1;04823 -1;07066 -1;07184 -1;05052 -1;05354 -1;07464 -1;07554 -1;05460 -1;0\
    5638 -1;07618 -1;07702 -1;06327 -1;06579 -1;07856 -1;08056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00843 P001.0452;04733 P001.0515;04823 P001.0505;05052 P001.0511;05354 P001.0506;05460 P001.051\
    4;05638 P001.0507;06327 P001.0512;06579 P001.0508;07066 P001.0493;07184 P001.0494;07464 P001.0\
    495;07554 P001.0496;07618 P001.0497;07702 P001.0498;07856 P001.0499;08056 P001.0500"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04720 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1117997) 8388608, degreeTerms% "04720 1;04726 -\
    1;16180 -1;16700 -1;16705 -1;17949 -1;16776 -1;18090 -1;21648 -1;21866 -1;16783 -1;21652 -1;18\
    101 -1;21878 -1;18286 -1;22239 -1;22249 -1;24251 -1;21755 -1;21826 -1;21838 -1;22488 -1;24493 \
    -1;24661 -1;24745 -1;24845 -1;24500 -1;24748 -1;24666 -1;24848 -1;24879 -1;24975 -1;24978 -1;2\
    5050 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04726 R001.0381;16180 R001.0382;16700 R001.0383;16705 R001.0384;17949 R001.0385;16776 R001.038\
    6;18090 R001.0387;21648 R001.0388;21866 R001.0389;16783 R001.0390;21652 R001.0391;18101 R001.0\
    392;21878 R001.0393;18286 R001.0394;22239 R001.0395;22249 R001.0396;24251 R001.0397;21755 R001\
    .0398;21826 R001.0399;21838 R001.0400;22488 R001.0401;24493 R001.0402;24661 R001.0403;24745 R0\
    01.0404;24845 R001.0405;24500 R001.0406;24748 R001.0407;24666 R001.0408;24848 R001.0409;24879 \
    R001.0410;24975 R001.0411;24978 R001.0412;25050 R001.0413"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04720 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1966401) 33554432, degreeTerms% "04720 1;04\
    725 -1;16218 -1;16700 -1;16864 -1;17949 -1;17978 -1;18090 -1;21805 -1;21866 -1;21629 -1;21\
    652 -1;21809 -1;21878 -1;22149 -1;22239 -1;24220 -1;24251 -1;18059 -1;21826 -1;18834 -1;22\
    488 -1;24634 -1;24661 -1;24790 -1;24845 -1;24703 -1;24748 -1;24793 -1;24848 -1;24920 -1;24\
    975 -1;25012 -1;25050 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04725 R001.0381;16218 R001.0414;16700 R001.0383;16864 R001.0415;17949 R001.0385;17978 R001.044\
    9;18090 R001.0387;21805 R001.0450;21866 R001.0389;21629 R001.0418;21652 R001.0391;21809 R001.0\
    419;21878 R001.0393;22149 R001.0420;22239 R001.0395;24220 R001.0421;24251 R001.0397;18059 R001\
    .0422;21826 R001.0399;18834 R001.0423;22488 R001.0401;24634 R001.0424;24661 R001.0403;24790 R0\
    01.0425;24845 R001.0405;24703 R001.0426;24748 R001.0407;24793 R001.0427;24848 R001.0409;24920 \
    R001.0428;24975 R001.0411;25012 R001.0429;25050 R001.0413"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04720 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2301647) 67108864, degreeTerms% "04720 1;04\
    724 -1;16221 -1;16705 -1;16864 -1;17949 -1;21625 -1;21648 -1;21805 -1;21866 -1;17982 -1;18\
    101 -1;21809 -1;21878 -1;22159 -1;22249 -1;24220 -1;24251 -1;18069 -1;21838 -1;18834 -1;22\
    488 -1;24700 -1;24745 -1;24790 -1;24845 -1;24639 -1;24666 -1;24793 -1;24848 -1;24923 -1;24\
    978 -1;25012 -1;25050 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04724 R001.0381;16221 R001.0430;16705 R001.0384;16864 R001.0415;17949 R001.0385;21625 R001.043\
    1;21648 R001.0388;21805 R001.0450;21866 R001.0389;17982 R001.0432;18101 R001.0392;21809 R001.0\
    419;21878 R001.0393;22159 R001.0433;22249 R001.0396;24220 R001.0421;24251 R001.0397;18069 R001\
    .0434;21838 R001.0400;18834 R001.0423;22488 R001.0401;24700 R001.0435;24745 R001.0404;24790 R0\
    01.0425;24845 R001.0405;24639 R001.0436;24666 R001.0408;24793 R001.0427;24848 R001.0409;24923 \
    R001.0437;24978 R001.0412;25012 R001.0429;25050 R001.0413"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04720 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-74487) 8388608, degreeTerms% "04720 1;0472\
    3 -1;16676 -1;16776 -1;17978 -1;18090 -1;21625 -1;21648 -1;21805 -1;21866 -1;18204 -1;1828\
    6 -1;22149 -1;22239 -1;22159 -1;22249 -1;24220 -1;24251 -1;24465 -1;24493 -1;24634 -1;2466\
    1 -1;24700 -1;24745 -1;24790 -1;24845 -1;24862 -1;24879 -1;24920 -1;24975 -1;24923 -1;2497\
    8 -1;25012 -1;25050 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04723 R001.0381;16676 R001.0438;16776 R001.0386;17978 R001.0449;18090 R001.0387;21625 R001.043\
    1;21648 R001.0388;21805 R001.0450;21866 R001.0389;18204 R001.0439;18286 R001.0394;22149 R001.0\
    420;22239 R001.0395;22159 R001.0433;22249 R001.0396;24220 R001.0421;24251 R001.0397;24465 R001\
    .0440;24493 R001.0402;24634 R001.0424;24661 R001.0403;24700 R001.0435;24745 R001.0404;24790 R0\
    01.0425;24845 R001.0405;24862 R001.0441;24879 R001.0410;24920 R001.0428;24975 R001.0411;24923 \
    R001.0437;24978 R001.0412;25012 R001.0429;25050 R001.0413"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04720 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1843045) 33554432, degreeTerms% "04720 1;04722 -\
    1;16683 -1;16783 -1;21629 -1;21652 -1;17982 -1;18101 -1;21809 -1;21878 -1;18204 -1;18286 -1;22\
    149 -1;22239 -1;22159 -1;22249 -1;24220 -1;24251 -1;24472 -1;24500 -1;24703 -1;24748 -1;24639 \
    -1;24666 -1;24793 -1;24848 -1;24862 -1;24879 -1;24920 -1;24975 -1;24923 -1;24978 -1;25012 -1;2\
    5050 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04722 R001.0381;16683 R001.0442;16783 R001.0390;21629 R001.0418;21652 R001.0391;17982 R001.043\
    2;18101 R001.0392;21809 R001.0419;21878 R001.0393;18204 R001.0439;18286 R001.0394;22149 R001.0\
    420;22239 R001.0395;22159 R001.0433;22249 R001.0396;24220 R001.0421;24251 R001.0397;24472 R001\
    .0443;24500 R001.0406;24703 R001.0426;24748 R001.0407;24639 R001.0436;24666 R001.0408;24793 R0\
    01.0427;24848 R001.0409;24862 R001.0441;24879 R001.0410;24920 R001.0428;24975 R001.0411;24923 \
    R001.0437;24978 R001.0412;25012 R001.0429;25050 R001.0413"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04720 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1315983) 16777216, degreeTerms% "04720 1;04\
    721 -1;17921 -1;21755 -1;18059 -1;21826 -1;18069 -1;21838 -1;18834 -1;22488 -1;24465 -1;24\
    493 -1;24634 -1;24661 -1;24700 -1;24745 -1;24790 -1;24845 -1;24472 -1;24500 -1;24703 -1;24\
    748 -1;24639 -1;24666 -1;24793 -1;24848 -1;24862 -1;24879 -1;24920 -1;24975 -1;24923 -1;24\
    978 -1;25012 -1;25050 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04721 R001.0381;17921 R001.0444;21755 R001.0398;18059 R001.0422;21826 R001.0399;18069 R001.043\
    4;21838 R001.0400;18834 R001.0423;22488 R001.0401;24465 R001.0440;24493 R001.0402;24634 R001.0\
    424;24661 R001.0403;24700 R001.0435;24745 R001.0404;24790 R001.0425;24845 R001.0405;24472 R001\
    .0443;24500 R001.0406;24703 R001.0426;24748 R001.0407;24639 R001.0436;24666 R001.0408;24793 R0\
    01.0427;24848 R001.0409;24862 R001.0441;24879 R001.0410;24920 R001.0428;24975 R001.0411;24923 \
    R001.0437;24978 R001.0412;25012 R001.0429;25050 R001.0413"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00002 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1387853) 8388608, degreeTerms% "00002 1;00003 \
    -1;00037 -1;00078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00003 P001.0469;00037 P001.0470;00078 P001.0443"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00002 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3070777) 33554432, degreeTerms% "00002 1;0000\
    7 -1;00021 -1;00078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00007 P001.0469;00021 P001.0442;00078 P001.0443"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00028 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-12285) 33554432, degreeTerms% "00028 1;00038 -\
    1;00127 -1;00414 -1;00290 -1;00596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00038 P001.0442;00127 P001.0471;00290 P001.0445;00414 P001.0472;00596 P001.0447"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00028 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3524545) 67108864, degreeTerms% "00028 1;0002\
    9 -1;00241 -1;00414 -1;00482 -1;00596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00029 P001.0442;00241 P001.0450;00414 P001.0472;00482 P001.0582;00596 P001.0447"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00028 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1373923) 16777216, degreeTerms% "00028 1;0003\
    2 -1;00170 -1;00290 -1;00482 -1;00596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00032 P001.0442;00170 P001.0583;00290 P001.0445;00482 P001.0582;00596 P001.0447"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03952


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00117 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2114313) 67108864, degreeTerms% "00117 1;00129 \
    -1;00729 -1;00948 -2;01626 -1;00879 -1;01524 -2;01778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00129 P001.0448;00729 R001.0452;00879 P001.0585;00948 R001.0453;01524 P001.0587;00948 P001.058\
    8;01524 P001.0589;01626 P001.0590;01778 P001.0591"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00117 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-110403) 16777216, degreeTerms% "00117 1;00118 -\
    1;00813 -1;00948 -1;01378 -1;01626 -1;01276 -1;01524 -1;01697 -1;01778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00118 P001.0471;00813 P001.0598;00948 R001.0453;01276 P001.0597;01524 P001.0587;01378 P001.059\
    4;01626 P001.0590;01697 P001.0595;01778 P001.0591"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-110403) 16777216, degreeTerms% "00117 1;00118 -\
    1;00813 -1;00948 -1;01378 -1;01626 -1;01276 -1;01524 -1;01697 -1;01778 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00117 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1062701) 67108864, degreeTerms% "00117 1;00122 \
    -1;00752 -1;00879 -1;01276 -2;01524 -2;01697 -1;01778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00122 P001.0448;00752 P001.0596;00879 P001.0585;01276 P001.0597;01524 P001.0587;01276 P001.059\
    3;01524 P001.0589;01697 P001.0595;01778 P001.0591"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00235 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-507889) 16777216, degreeTerms% "00235 1;00245 -\
    1;00817 -1;01253 -1;01383 -1;02160 -1;01964 -1;02249 -1;02732 -1;03065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00245 P001.0464;00817 P001.0452;01253 P001.0453;01383 P001.0454;02160 P001.0455;01964 P001.045\
    6;02249 P001.0457;02732 P001.0458;03065 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00235 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1804185) 67108864, degreeTerms% "00235 1;00241 -\
    1;00867 -1;01253 -1;01912 -1;02160 -1;01415 -1;02249 -1;02775 -1;03065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00241 P001.0464;00867 P001.0465;01253 P001.0453;01912 P001.0461;02160 P001.0455;01415 P001.046\
    6;02249 P001.0457;02775 P001.0463;03065 P001.0459"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00235 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-229375) 4194304, degreeTerms% "00235 1;0023\
    8 -1;01088 -1;01383 -1;01912 -1;02160 -1;02516 -1;02732 -1;02775 -1;03065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00238 P001.0464;01088 P001.0460;01383 P001.0454;01912 P001.0461;02160 P001.0455;02516 P001.047\
    3;02732 P001.0458;02775 P001.0463;03065 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00235 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-5920095) 67108864, degreeTerms% "00235 1;00236 \
    -1;01003 -1;01964 -1;01415 -1;02249 -1;02516 -1;02732 -1;02775 -1;03065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00236 P001.0464;01003 P001.0474;01964 P001.0456;01415 P001.0466;02249 P001.0457;02516 P001.047\
    3;02732 P001.0458;02775 P001.0463;03065 P001.0459"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00803 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1641859) 67108864, degreeTerms% "00803 1;00818 \
    -1;03812 -1;04819 -1;04024 -1;05342 -1;04099 -1;05618 -1;04597 -1;06552 -1;04783 -1;07156 -1;0\
    5305 -1;07529 -1;05582 -1;07679 -1;06509 -1;08042 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00818 P001.0452;03812 P004.1366;04024 P001.0502;04099 P001.0503;04597 P001.0504;04783 P001.048\
    6;05305 P001.0488;05582 P001.0490;06509 P001.0492;04819 R001.0380;05342 P001.0506;05618 P001.0\
    507;06552 P001.0508;07156 P001.0494;07529 P001.0496;07679 P001.0498;08042 P001.0500"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00803 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-150547) 33554432, degreeTerms% "00803 1;00804 -\
    1;04730 -1;04819 -1;05047 -1;05342 -1;05451 -1;05618 -1;06300 -1;06552 -1;07038 -1;07156 -1;07\
    439 -1;07529 -1;07595 -1;07679 -1;07842 -1;08042 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00804 P001.0452;04730 P001.0515;04819 R001.0380;05047 P001.0511;05342 P001.0506;05451 P004.130\
    3;05618 P001.0507;06300 P001.0512;06552 P001.0508;07038 P001.0493;07156 P001.0494;07439 P001.0\
    495;07529 P001.0496;07595 P001.0497;07679 P001.0498;07842 P001.0499;08042 P001.0500"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00803 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-729693) 16777216, degreeTerms% "00803 1;00813 \
    -1;03883 -1;04024 -1;05047 -1;05342 -1;04515 -1;04597 -1;06300 -1;06552 -1;05013 -1;05305 -1;0\
    7439 -1;07529 -1;06257 -1;06509 -1;07842 -1;08042 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00813 P001.0452;03883 P001.0509;04024 P001.0502;04515 P001.0510;04597 P001.0504;05013 P001.048\
    7;05305 P001.0488;06257 P001.0491;06509 P001.0492;05047 P001.0511;05342 P001.0506;06300 P001.0\
    512;06552 P001.0508;07439 P001.0495;07529 P001.0496;07842 P001.0499;08042 P001.0500"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00803 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (128491) 4194304, degreeTerms% "00803 1;0080\
    9 -1;03923 -1;04099 -1;05451 -1;05618 -1;04515 -1;04597 -1;06300 -1;06552 -1;05410 -1;0558\
    2 -1;07595 -1;07679 -1;06257 -1;06509 -1;07842 -1;08042 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00809 P001.0452;03923 P001.0513;04099 P001.0503;04515 P001.0510;04597 P001.0504;05410 P001.048\
    9;05582 P001.0490;06257 P001.0491;06509 P001.0492;05451 P004.1303;05618 P001.0507;06300 P001.0\
    512;06552 P001.0508;07595 P001.0497;07679 P001.0498;07842 P001.0499;08042 P001.0500"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00803 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1839385) 33554432, degreeTerms% "00803 1;0\
    0806 -1;04695 -1;04783 -1;07038 -1;07156 -1;05013 -1;05305 -1;07439 -1;07529 -1;05410 -1;0\
    5582 -1;07595 -1;07679 -1;06257 -1;06509 -1;07842 -1;08042 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00806 P001.0452;04695 P001.0485;04783 P001.0486;05013 P001.0487;05305 P001.0488;05410 P001.048\
    9;05582 P001.0490;06257 P001.0491;06509 P001.0492;07038 P001.0493;07156 P001.0494;07439 P001.0\
    495;07529 P001.0496;07595 P001.0497;07679 P001.0498;07842 P001.0499;08042 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04727 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (788303) 67108864, degreeTerms% "04727 1;04731 -\
    1;16181 -1;16712 -2;17954 -1;16784 -2;18104 -2;21656 -2;21882 -2;18289 -1;22250 -2;24252 -1;21\
    762 -1;21855 -2;22498 -1;24501 -2;24668 -2;24750 -2;24850 -2;24881 -1;24980 -2;25051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04731 R001.0445;16181 R001.0382;16712 R001.0383;16712 R001.0384;17954 R001.0385;16784 R001.038\
    6;18104 R001.0387;21656 R001.0388;21882 R001.0389;16784 R001.0390;21656 R001.0391;18104 R001.0\
    392;21882 R001.0393;18289 R001.0394;22250 R001.0395;22250 R001.0396;24252 R001.0397;21762 R001\
    .0398;21855 R001.0399;21855 R001.0400;22498 R001.0401;24501 R001.0402;24668 R001.0403;24750 R0\
    01.0404;24850 R001.0405;24501 R001.0406;24750 R001.0407;24668 R001.0408;24850 R001.0409;24881 \
    R001.0410;24980 R001.0411;24980 R001.0412;25051 R001.0413"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04727 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-597275) 16777216, degreeTerms% "04727 1;04730 \
    -1;16227 -1;16712 -1;16874 -1;17954 -1;17985 -1;18104 -1;21813 -2;21882 -2;21632 -1;21656 -1;2\
    2160 -1;22250 -1;24221 -1;24252 -1;18080 -1;21855 -1;18840 -1;22498 -1;24641 -1;24668 -1;2479\
    5 -2;24850 -2;24705 -1;24750 -1;24925 -1;24980 -1;25013 -1;25051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04730 R001.0445;16227 R001.0414;16712 R001.0383;16874 R001.0415;17954 R001.0385;17985 R001.041\
    6;18104 R001.0387;21813 R001.0417;21882 R001.0389;21632 R001.0418;21656 R001.0391;21813 R001.0\
    419;21882 R001.0393;22160 R001.0420;22250 R001.0395;24221 R001.0421;24252 R001.0397;18080 R001\
    .0422;21855 R001.0399;18840 R001.0423;22498 R001.0401;24641 R001.0424;24668 R001.0403;24795 R0\
    01.0425;24850 R001.0405;24705 R001.0426;24750 R001.0407;24795 R001.0427;24850 R001.0409;24925 \
    R001.0428;24980 R001.0411;25013 R001.0429;25051 R001.0413"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04727 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-597275) 16777216, degreeTerms% "04727 1;04730 \
    -1;16227 -1;16712 -1;16874 -1;17954 -1;21632 -1;21656 -1;21813 -2;21882 -2;17985 -1;18104 -1;2\
    2160 -1;22250 -1;24221 -1;24252 -1;18080 -1;21855 -1;18840 -1;22498 -1;24705 -1;24750 -1;2479\
    5 -2;24850 -2;24641 -1;24668 -1;24925 -1;24980 -1;25013 -1;25051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04730 R001.0445;16227 R001.0414;16712 R001.0383;16874 R001.0415;17954 R001.0385;17985 R001.041\
    6;18104 R001.0387;21813 R001.0417;21882 R001.0389;21632 R001.0418;21656 R001.0391;21813 R001.0\
    419;21882 R001.0393;22160 R001.0420;22250 R001.0395;24221 R001.0421;24252 R001.0397;18080 R001\
    .0422;21855 R001.0399;18840 R001.0423;22498 R001.0401;24641 R001.0424;24668 R001.0403;24795 R0\
    01.0425;24850 R001.0405;24705 R001.0426;24750 R001.0407;24795 R001.0427;24850 R001.0409;24925 \
    R001.0428;24980 R001.0411;25013 R001.0429;25051 R001.0413"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03952
end
end

/- ENReplay.Batches.Degree.B0062 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03968


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04727 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-340623) 33554432, degreeTerms% "04727 1;04729 -\
    1;16684 -1;16784 -1;17985 -1;18104 -1;21632 -1;21656 -1;21813 -1;21882 -1;18207 -1;18289 -1;22\
    160 -2;22250 -2;24221 -1;24252 -1;24467 -1;24501 -1;24641 -1;24668 -1;24705 -1;24750 -1;24795 \
    -1;24850 -1;24864 -1;24881 -1;24925 -2;24980 -2;25013 -1;25051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04729 R001.0445;16684 R001.0438;16784 R001.0386;17985 R001.0416;18104 R001.0387;21632 R001.043\
    1;21656 R001.0388;21813 R001.0417;21882 R001.0389;18207 R001.0439;18289 R001.0394;22160 R001.0\
    420;22250 R001.0395;22160 R001.0433;22250 R001.0396;24221 R001.0421;24252 R001.0397;24467 R001\
    .0440;24501 R001.0402;24641 R001.0424;24668 R001.0403;24705 R001.0435;24750 R001.0404;24795 R0\
    01.0425;24850 R001.0405;24864 R001.0441;24881 R001.0410;24925 R001.0428;24980 R001.0411;24925 \
    R001.0437;24980 R001.0412;25013 R001.0429;25051 R001.0413"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04727 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-340623) 33554432, degreeTerms% "04727 1;04729 -\
    1;16684 -1;16784 -1;21632 -1;21656 -1;17985 -1;18104 -1;21813 -1;21882 -1;18207 -1;18289 -1;22\
    160 -2;22250 -2;24221 -1;24252 -1;24467 -1;24501 -1;24705 -1;24750 -1;24641 -1;24668 -1;24795 \
    -1;24850 -1;24864 -1;24881 -1;24925 -2;24980 -2;25013 -1;25051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04729 R001.0445;16684 R001.0438;16784 R001.0386;17985 R001.0416;18104 R001.0387;21632 R001.043\
    1;21656 R001.0388;21813 R001.0417;21882 R001.0389;18207 R001.0439;18289 R001.0394;22160 R001.0\
    420;22250 R001.0395;22160 R001.0433;22250 R001.0396;24221 R001.0421;24252 R001.0397;24467 R001\
    .0440;24501 R001.0402;24641 R001.0424;24668 R001.0403;24705 R001.0435;24750 R001.0404;24795 R0\
    01.0425;24850 R001.0405;24864 R001.0441;24881 R001.0410;24925 R001.0428;24980 R001.0411;24925 \
    R001.0437;24980 R001.0412;25013 R001.0429;25051 R001.0413"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04727 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-6110535) 67108864, degreeTerms% "04727 1;04728 \
    -1;17918 -1;21762 -1;18080 -2;21855 -2;18840 -1;22498 -1;24467 -2;24501 -2;24641 -2;24668 -2;2\
    4705 -2;24750 -2;24795 -2;24850 -2;24864 -1;24881 -1;24925 -2;24980 -2;25013 -1;25051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04728 R001.0445;17918 R001.0454;21762 R001.0398;18080 R001.0422;21855 R001.0399;18080 R001.043\
    4;21855 R001.0400;18840 R001.0423;22498 R001.0401;24467 R001.0440;24501 R001.0402;24641 R001.0\
    424;24668 R001.0403;24705 R001.0435;24750 R001.0404;24795 R001.0425;24850 R001.0405;24467 R001\
    .0447;24501 R001.0406;24705 R001.0426;24750 R001.0407;24641 R001.0436;24668 R001.0408;24795 R0\
    01.0427;24850 R001.0409;24864 R001.0441;24881 R001.0410;24925 R001.0428;24980 R001.0411;24925 \
    R001.0437;24980 R001.0412;25013 R001.0429;25051 R001.0413"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4155515) 33554432, degreeTerms% "00256 1;00262 \
    -1;00854 -1;01266 -1;01403 -1;02196 -1;01927 -1;02191 -1;02766 -1;03080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00262 P001.0464;00854 P001.0465;01266 P001.0453;01927 P001.0461;02191 P001.0455;01403 P001.046\
    6;02196 P001.0457;02766 P001.0463;03080 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1684803) 33554432, degreeTerms% "00256 1;00266 \
    -1;00849 -1;01266 -1;01932 -1;02196 -1;01394 -1;02191 -1;02754 -1;03080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00266 P001.0451;00849 P001.0452;01266 P001.0453;01394 P001.0454;02191 P001.0455;01932 P001.045\
    6;02196 P001.0457;02754 P001.0458;03080 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (5716117) 33554432, degreeTerms% "00256 1;00257 -\
    1;01062 -1;01403 -1;01932 -1;02196 -1;02542 -1;02766 -1;02754 -1;03080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00257 P001.0464;01062 P001.0474;01932 P001.0456;01403 P001.0466;02196 P001.0457;02542 P001.047\
    6;02754 P001.0458;02766 P001.0463;03080 P001.0459"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-22613215) 33554432, degreeTerms% "00256 1;0025\
    9 -1;01058 -1;01927 -1;01394 -1;02191 -1;02542 -1;02766 -1;02754 -1;03080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00259 P001.0464;01058 P001.0475;01394 P001.0454;01927 P001.0461;02191 P001.0455;02542 P001.047\
    6;02754 P001.0458;02766 P001.0463;03080 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00840 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-446875) 16777216, degreeTerms% "00840 1;00855 -\
    1;03824 -1;04044 -1;04825 -1;05356 -1;04110 -1;04614 -1;05639 -1;06580 -1;04803 -1;05326 -1;07\
    183 -1;07553 -1;05610 -1;06544 -1;07701 -1;08055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00855 P001.0452;03824 P004.1366;04044 P001.0502;04110 P001.0503;04614 P001.0504;04803 P001.048\
    6;05326 P001.0488;05610 P001.0490;06544 P001.0492;04825 R001.0380;05356 P001.0506;05639 P001.0\
    507;06580 P001.0508;07183 P001.0494;07553 P001.0496;07701 P001.0498;08055 P001.0500"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00840 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-313159) 16777216, degreeTerms% "00840 1;00850 -\
    1;03894 -1;04044 -1;05053 -1;05356 -1;04526 -1;04614 -1;06328 -1;06580 -1;05031 -1;05326 -1;07\
    463 -1;07553 -1;06292 -1;06544 -1;07855 -1;08055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00850 P001.0452;03894 P001.0509;04044 P001.0502;04526 P001.0510;04614 P001.0504;05031 P001.048\
    7;05326 P001.0488;06292 P001.0491;06544 P001.0492;05053 P001.0511;05356 P001.0506;06328 P001.0\
    512;06580 P001.0508;07463 P001.0495;07553 P001.0496;07855 P001.0499;08055 P001.0500"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00840 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1489799) 67108864, degreeTerms% "00840 1;00841 \
    -1;04736 -1;04825 -1;05053 -1;05356 -1;05462 -1;05639 -1;06328 -1;06580 -1;07065 -1;07183 -1;0\
    7463 -1;07553 -1;07617 -1;07701 -1;07855 -1;08055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00841 P001.0452;04736 P001.0515;04825 R001.0380;05053 P001.0511;05356 P001.0506;05462 P001.051\
    4;05639 P001.0507;06328 P001.0512;06580 P001.0508;07065 P001.0493;07183 P001.0494;07463 P001.0\
    495;07553 P001.0496;07617 P001.0497;07701 P001.0498;07855 P001.0499;08055 P001.0500"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00840 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1529389) 67108864, degreeTerms% "00840 1;00846 \
    -1;03936 -1;04110 -1;04526 -1;04614 -1;05462 -1;05639 -1;06328 -1;06580 -1;05436 -1;05610 -1;0\
    6292 -1;06544 -1;07617 -1;07701 -1;07855 -1;08055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00846 P001.0452;03936 P001.0513;04110 P001.0503;04526 P001.0510;04614 P001.0504;05436 P001.048\
    9;05610 P001.0490;06292 P001.0491;06544 P001.0492;05462 P001.0514;05639 P001.0507;06328 P001.0\
    512;06580 P001.0508;07617 P001.0497;07701 P001.0498;07855 P001.0499;08055 P001.0500"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00840 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-7315031) 67108864, degreeTerms% "00840 1;0\
    0843 -1;04721 -1;04803 -1;05031 -1;05326 -1;07065 -1;07183 -1;07463 -1;07553 -1;05436 -1;0\
    5610 -1;06292 -1;06544 -1;07617 -1;07701 -1;07855 -1;08055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00843 P001.0452;04721 P001.0485;04803 P001.0486;05031 P001.0487;05326 P001.0488;05436 P001.048\
    9;05610 P001.0490;06292 P001.0491;06544 P001.0492;07065 P001.0493;07183 P001.0494;07463 P001.0\
    495;07553 P001.0496;07617 P001.0497;07701 P001.0498;07855 P001.0499;08055 P001.0500"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04732 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-6790063) 67108864, degreeTerms% "04732 1;0\
    4738 -1;16183 -1;16714 -1;16715 -1;17956 -1;16786 -1;18106 -1;21657 -1;21884 -1;16785 -1;2\
    1659 -1;18108 -1;21887 -1;18291 -1;22255 -1;22252 -1;24255 -1;21760 -1;21841 -1;21850 -1;2\
    2495 -1;24505 -1;24670 -1;24751 -1;24851 -1;24504 -1;24752 -1;24671 -1;24852 -1;24883 -1;2\
    4981 -1;24982 -1;25052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04738 R001.0381;16183 R001.0382;16714 R001.0383;16715 R001.0384;17956 R001.0385;16786 R001.038\
    6;18106 R001.0387;21657 R001.0388;21884 R001.0389;16785 R001.0390;21659 R001.0391;18108 R001.0\
    392;21887 R001.0393;18291 R001.0455;22255 R001.0395;22252 R001.0396;24255 R001.0397;21760 R001\
    .0398;21841 R001.0399;21850 R001.0400;22495 R001.0401;24505 R001.0402;24670 R001.0403;24751 R0\
    01.0404;24851 R001.0405;24504 R001.0406;24752 R001.0407;24671 R001.0408;24852 R001.0409;24883 \
    R001.0456;24981 R001.0411;24982 R001.0412;25052 R001.0413"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04732 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-953) 65536, degreeTerms% "04732 1;04737 -1;162\
    22 -1;16714 -1;16873 -1;17956 -1;17986 -1;18106 -1;21814 -1;21884 -1;21634 -1;21659 -1;21817 -\
    1;21887 -1;22165 -1;22255 -1;24224 -1;24255 -1;18071 -1;21841 -1;18839 -1;22495 -1;24643 -1;24\
    670 -1;24796 -1;24851 -1;24707 -1;24752 -1;24797 -1;24852 -1;24926 -1;24981 -1;25014 -1;25052 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04737 R001.0381;16222 R001.0414;16714 R001.0383;16873 R001.0415;17956 R001.0385;17986 R001.041\
    6;18106 R001.0387;21814 R001.0417;21884 R001.0389;21634 R001.0418;21659 R001.0391;21817 R001.0\
    419;21887 R001.0393;22165 R001.0420;22255 R001.0395;24224 R001.0421;24255 R001.0397;18071 R001\
    .0422;21841 R001.0399;18839 R001.0423;22495 R001.0401;24643 R001.0424;24670 R001.0403;24796 R0\
    01.0425;24851 R001.0405;24707 R001.0426;24752 R001.0407;24797 R001.0427;24852 R001.0409;24926 \
    R001.0428;24981 R001.0411;25014 R001.0429;25052 R001.0413"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04732 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (401015) 16777216, degreeTerms% "04732 1;04736 -\
    1;16228 -1;16715 -1;16873 -1;17956 -1;21633 -1;21657 -1;21814 -1;21884 -1;17988 -1;18108 -1;21\
    817 -1;21887 -1;22162 -1;22252 -1;24224 -1;24255 -1;18078 -1;21850 -1;18839 -1;22495 -1;24706 \
    -1;24751 -1;24796 -1;24851 -1;24644 -1;24671 -1;24797 -1;24852 -1;24927 -1;24982 -1;25014 -1;2\
    5052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04736 R001.0381;16228 R001.0430;16715 R001.0384;16873 R001.0415;17956 R001.0385;21633 R001.043\
    1;21657 R001.0388;21814 R001.0417;21884 R001.0389;17988 R001.0432;18108 R001.0392;21817 R001.0\
    419;21887 R001.0393;22162 R001.0433;22252 R001.0396;24224 R001.0421;24255 R001.0397;18078 R001\
    .0434;21850 R001.0400;18839 R001.0423;22495 R001.0401;24706 R001.0435;24751 R001.0404;24796 R0\
    01.0425;24851 R001.0405;24644 R001.0436;24671 R001.0408;24797 R001.0427;24852 R001.0409;24927 \
    R001.0437;24982 R001.0412;25014 R001.0429;25052 R001.0413"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04732 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2480115) 67108864, degreeTerms% "04732 1;0\
    4735 -1;16687 -1;16786 -1;17986 -1;18106 -1;21633 -1;21657 -1;21814 -1;21884 -1;18209 -1;1\
    8291 -1;22165 -1;22255 -1;22162 -1;22252 -1;24224 -1;24255 -1;24472 -1;24505 -1;24643 -1;2\
    4670 -1;24706 -1;24751 -1;24796 -1;24851 -1;24866 -1;24883 -1;24926 -1;24981 -1;24927 -1;2\
    4982 -1;25014 -1;25052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04735 R001.0381;16687 R001.0438;16786 R001.0386;17986 R001.0416;18106 R001.0387;21633 R001.043\
    1;21657 R001.0388;21814 R001.0417;21884 R001.0389;18209 R001.0457;18291 R001.0455;22165 R001.0\
    420;22255 R001.0395;22162 R001.0433;22252 R001.0396;24224 R001.0421;24255 R001.0397;24472 R001\
    .0440;24505 R001.0402;24643 R001.0424;24670 R001.0403;24706 R001.0435;24751 R001.0404;24796 R0\
    01.0425;24851 R001.0405;24866 R001.0458;24883 R001.0456;24926 R001.0428;24981 R001.0411;24927 \
    R001.0437;24982 R001.0412;25014 R001.0429;25052 R001.0413"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03984


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04732 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (152663) 2097152, degreeTerms% "04732 1;0473\
    4 -1;16685 -1;16785 -1;21634 -1;21659 -1;17988 -1;18108 -1;21817 -1;21887 -1;18209 -1;1829\
    1 -1;22165 -1;22255 -1;22162 -1;22252 -1;24224 -1;24255 -1;24470 -1;24504 -1;24707 -1;2475\
    2 -1;24644 -1;24671 -1;24797 -1;24852 -1;24866 -1;24883 -1;24926 -1;24981 -1;24927 -1;2498\
    2 -1;25014 -1;25052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04734 R001.0381;16685 R001.0442;16785 R001.0390;21634 R001.0418;21659 R001.0391;17988 R001.043\
    2;18108 R001.0392;21817 R001.0419;21887 R001.0393;18209 R001.0457;18291 R001.0455;22165 R001.0\
    420;22255 R001.0395;22162 R001.0433;22252 R001.0396;24224 R001.0421;24255 R001.0397;24470 R001\
    .0447;24504 R001.0406;24707 R001.0426;24752 R001.0407;24644 R001.0436;24671 R001.0408;24797 R0\
    01.0427;24852 R001.0409;24866 R001.0458;24883 R001.0456;24926 R001.0428;24981 R001.0411;24927 \
    R001.0437;24982 R001.0412;25014 R001.0429;25052 R001.0413"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04732 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-422593) 16777216, degreeTerms% "04732 1;04733 -\
    1;17921 -1;21760 -1;18071 -1;21841 -1;18078 -1;21850 -1;18839 -1;22495 -1;24472 -1;24505 -1;24\
    643 -1;24670 -1;24706 -1;24751 -1;24796 -1;24851 -1;24470 -1;24504 -1;24707 -1;24752 -1;24644 \
    -1;24671 -1;24797 -1;24852 -1;24866 -1;24883 -1;24926 -1;24981 -1;24927 -1;24982 -1;25014 -1;2\
    5052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04733 R001.0381;17921 R001.0454;21760 R001.0398;18071 R001.0422;21841 R001.0399;18078 R001.043\
    4;21850 R001.0400;18839 R001.0423;22495 R001.0401;24472 R001.0440;24505 R001.0402;24643 R001.0\
    424;24670 R001.0403;24706 R001.0435;24751 R001.0404;24796 R001.0425;24851 R001.0405;24470 R001\
    .0447;24504 R001.0406;24707 R001.0426;24752 R001.0407;24644 R001.0436;24671 R001.0408;24797 R0\
    01.0427;24852 R001.0409;24866 R001.0458;24883 R001.0456;24926 R001.0428;24981 R001.0411;24927 \
    R001.0437;24982 R001.0412;25014 R001.0429;25052 R001.0413"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-12503719) 67108864, degreeTerms% "00001 1;0000\
    2 -1;00027 -1;00074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00002 P001.0469;00027 P001.0470;00074 P001.0443"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1160419) 8388608, degreeTerms% "00001 1;00006 -\
    1;00017 -1;00074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00006 P001.0469;00017 P001.0442;00074 P001.0443"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00014 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4265115) 67108864, degreeTerms% "00014 1;00015 \
    -1;00231 -1;00405 -1;00472 -1;00577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00015 P001.0442;00231 P001.0450;00405 P001.0472;00472 P001.0446;00577 P001.0447"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00014 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-185343) 16777216, degreeTerms% "00014 1;00029 -\
    1;00115 -1;00405 -1;00271 -1;00577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00029 P001.0442;00115 P001.0471;00271 P001.0445;00405 P001.0472;00577 P001.0447"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00014 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-315033) 16777216, degreeTerms% "00014 1;00019 -\
    1;00163 -1;00472 -1;00271 -1;00577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00019 P001.0442;00163 P001.0444;00271 P001.0445;00472 P001.0446;00577 P001.0447"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00228 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (759123) 67108864, degreeTerms% "00228 1;0023\
    3 -1;00872 -1;01250 -1;01910 -1;02157 -1;01425 -1;02255 -1;02780 -1;03063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00233 P001.0464;00872 P002.0641;01250 P001.0453;01910 P002.0640;02157 P001.0516;01425 P001.046\
    6;02255 P001.0457;02780 P001.0517;03063 P001.0459"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00228 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (78509) 8388608, degreeTerms% "00228 1;00243 -1;0\
    0815 -1;01250 -1;01381 -1;02157 -1;01970 -1;02255 -1;02725 -1;03063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00243 P001.0464;00815 P001.0452;01250 P001.0453;01381 P001.0518;02157 P001.0516;01970 P001.045\
    6;02255 P001.0457;02725 P001.0458;03063 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00228 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-158995) 8388608, degreeTerms% "00228 1;0023\
    0 -1;01086 -1;01910 -1;01381 -1;02157 -1;02522 -1;02780 -1;02725 -1;03063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00230 P001.0464;01086 P001.0460;01381 P001.0518;01910 P002.0640;02157 P001.0516;02522 P001.046\
    7;02725 P001.0458;02780 P001.0517;03063 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00228 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (920441) 67108864, degreeTerms% "00228 1;00229 -\
    1;01009 -1;01425 -1;01970 -1;02255 -1;02522 -1;02780 -1;02725 -1;03063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00229 P001.0464;01009 P001.0474;01970 P001.0456;01425 P001.0466;02255 P001.0457;02522 P001.046\
    7;02725 P001.0458;02780 P001.0517;03063 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01079 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2089243) 67108864, degreeTerms% "01079 1;0\
    1082 -1;04745 -1;05147 -1;05196 -1;05867 -1;07096 -1;08277 -1;08573 -1;08764 -1;07077 -1;0\
    8646 -1;08335 -1;08904 -1;09795 -1;10012 -1;10047 -1;10207 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01082 P001.0608;04745 P001.0633;05147 P001.0611;05196 P001.0626;05867 R001.0459;07096 P001.063\
    4;08277 R001.0460;08573 P001.0628;08764 P001.0616;07077 P001.0635;08646 P001.0619;08335 R001.0\
    461;08904 P001.0620;09795 P002.0647;10012 P001.0623;10047 P001.0632;10207 P001.0624"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01079 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (145183) 33554432, degreeTerms% "01079 1;01091 -\
    1;03926 -1;05147 -1;04248 -1;05867 -1;05451 -1;08277 -1;06300 -1;08764 -1;06026 -1;08646 -1;06\
    363 -1;08904 -1;09576 -1;10012 -1;09735 -1;10207 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01091 P001.0608;03926 P001.0609;04248 R001.0462;05147 P001.0611;05867 R001.0459;05451 P002.064\
    6;06300 P001.0614;08277 R001.0460;08764 P001.0616;06026 P001.0617;06363 P001.0618;08646 P001.0\
    619;08904 P001.0620;09576 P001.0621;09735 P001.0622;10012 P001.0623;10207 P001.0624"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01079 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1182773) 33554432, degreeTerms% "01079 1;01086 \
    -1;03964 -1;05196 -1;04248 -1;05867 -1;06001 -1;08573 -1;06300 -1;08764 -1;05468 -1;08335 -1;0\
    6363 -1;08904 -1;09602 -1;10047 -1;09735 -1;10207 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01086 P001.0608;03964 P001.0625;04248 R001.0462;05196 P001.0626;05867 R001.0459;06001 P001.062\
    7;06300 P001.0614;08573 P001.0628;08764 P001.0616;05468 P001.0629;06363 P001.0618;08335 R001.0\
    461;08904 P001.0620;09602 P002.0642;09735 P001.0622;10047 P001.0632;10207 P001.0624"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01079 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1819231) 67108864, degreeTerms% "01079 1;0\
    1081 -1;04971 -1;07096 -1;05451 -1;08277 -1;06001 -1;08573 -1;06300 -1;08764 -1;09493 -1;0\
    9795 -1;09576 -1;10012 -1;09602 -1;10047 -1;09735 -1;10207 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01081 P001.0608;04971 P001.0637;05451 P002.0646;06001 P001.0627;06300 P001.0614;07096 P001.063\
    4;08277 R001.0460;08573 P001.0628;08764 P001.0616;09493 P002.0643;09576 P001.0621;09602 P002.0\
    642;09735 P001.0622;09795 P002.0647;10012 P001.0623;10047 P001.0632;10207 P001.0624"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01079 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (31765) 67108864, degreeTerms% "01079 1;0108\
    0 -1;04940 -1;07077 -1;06026 -1;08646 -1;05468 -1;08335 -1;06363 -1;08904 -1;09493 -1;0979\
    5 -1;09576 -1;10012 -1;09602 -1;10047 -1;09735 -1;10207 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01080 P001.0608;04940 P002.0644;06026 P001.0617;05468 P001.0629;06363 P001.0618;07077 P001.063\
    5;08646 P001.0619;08335 R001.0461;08904 P001.0620;09493 P002.0643;09576 P001.0621;09602 P002.0\
    642;09735 P001.0622;09795 P002.0647;10012 P001.0623;10047 P001.0632;10207 P001.0624"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04000


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-34541) 8388608, degreeTerms% "00225 1;00231 -1;\
    00871 -1;01248 -1;01424 -1;02254 -1;01908 -1;02155 -1;02779 -1;03061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00231 P001.0464;00871 P001.0465;01248 P001.0453;01908 P001.0461;02155 P001.0516;01424 P001.046\
    6;02254 P001.0457;02779 P001.0517;03061 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-519383) 33554432, degreeTerms% "00225 1;00241 -\
    1;00812 -1;01248 -1;01969 -1;02254 -1;01375 -1;02155 -1;02720 -1;03061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00241 P001.0464;00812 P001.0452;01248 P001.0453;01375 P001.0518;02155 P001.0516;01969 P001.045\
    6;02254 P001.0457;02720 P001.0458;03061 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (4107581) 67108864, degreeTerms% "00225 1;00226 -\
    1;01007 -1;01424 -1;01969 -1;02254 -1;02514 -1;02779 -1;02720 -1;03061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00226 P001.0464;01007 P001.0474;01969 P001.0456;01424 P001.0466;02254 P001.0457;02514 P001.046\
    7;02720 P001.0458;02779 P001.0517;03061 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-6066445) 67108864, degreeTerms% "00225 1;00228 \
    -1;01079 -1;01908 -1;01375 -1;02155 -1;02514 -1;02779 -1;02720 -1;03061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00228 P001.0464;01079 P001.0460;01375 P001.0518;01908 P001.0461;02155 P001.0516;02514 P001.046\
    7;02720 P001.0458;02779 P001.0517;03061 P001.0459"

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
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00861 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-241505) 16777216, degreeTerms% "00861 1;00872 -\
    1;03830 -1;04063 -1;04837 -1;05391 -1;04117 -1;04632 -1;05681 -1;06650 -1;04835 -1;05389 -1;07\
    210 -1;07560 -1;05680 -1;06649 -1;07708 -1;08062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00872 P001.0452;03830 P004.1366;04063 P001.0502;04117 P001.0503;04632 P001.0504;04835 P001.048\
    6;05389 P001.0488;05680 P001.0490;06649 P001.0492;04837 R001.0380;05391 P001.0506;05681 P001.0\
    507;06650 P001.0508;07210 P001.0494;07560 P001.0496;07708 P001.0498;08062 P001.0500"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00861 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (5546691) 67108864, degreeTerms% "00861 1;00868 -\
    1;03885 -1;04063 -1;05048 -1;05391 -1;04539 -1;04632 -1;06398 -1;06650 -1;05046 -1;05389 -1;07\
    470 -1;07560 -1;06397 -1;06649 -1;07862 -1;08062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00868 P001.0452;03885 P001.0519;04063 P001.0502;04539 P001.0510;04632 P001.0504;05046 P001.052\
    0;05389 P001.0488;06397 P001.0491;06649 P001.0492;05048 P001.0521;05391 P001.0506;06398 P001.0\
    512;06650 P001.0508;07470 P001.0495;07560 P001.0496;07862 P001.0499;08062 P001.0500"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00861 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (2478887) 67108864, degreeTerms% "00861 1;00862 -\
    1;04743 -1;04837 -1;05048 -1;05391 -1;05481 -1;05681 -1;06398 -1;06650 -1;07092 -1;07210 -1;07\
    470 -1;07560 -1;07624 -1;07708 -1;07862 -1;08062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00862 P001.0452;04743 P001.0515;04837 R001.0380;05048 P001.0521;05391 P001.0506;05481 P001.051\
    4;05681 P001.0507;06398 P001.0512;06650 P001.0508;07092 P001.0493;07210 P001.0494;07470 P001.0\
    495;07560 P001.0496;07624 P001.0497;07708 P001.0498;07862 P001.0499;08062 P001.0500"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00861 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (634693) 16777216, degreeTerms% "00861 1;0086\
    5 -1;03950 -1;04117 -1;04539 -1;04632 -1;05481 -1;05681 -1;06398 -1;06650 -1;05479 -1;0568\
    0 -1;06397 -1;06649 -1;07624 -1;07708 -1;07862 -1;08062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00865 P001.0452;03950 P001.0513;04117 P001.0503;04539 P001.0510;04632 P001.0504;05479 P001.048\
    9;05680 P001.0490;06397 P001.0491;06649 P001.0492;05481 P001.0514;05681 P001.0507;06398 P001.0\
    512;06650 P001.0508;07624 P001.0497;07708 P001.0498;07862 P001.0499;08062 P001.0500"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00861 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-8082767) 67108864, degreeTerms% "00861 1;00863 \
    -1;04740 -1;04835 -1;05046 -1;05389 -1;07092 -1;07210 -1;07470 -1;07560 -1;05479 -1;05680 -1;0\
    6397 -1;06649 -1;07624 -1;07708 -1;07862 -1;08062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00863 P001.0452;04740 P001.0522;04835 P001.0486;05046 P001.0520;05389 P001.0488;05479 P001.048\
    9;05680 P001.0490;06397 P001.0491;06649 P001.0492;07092 P001.0493;07210 P001.0494;07470 P001.0\
    495;07560 P001.0496;07624 P001.0497;07708 P001.0498;07862 P001.0499;08062 P001.0500"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04739 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-617187) 8388608, degreeTerms% "04739 1;0474\
    5 -1;16184 -1;16719 -1;16721 -1;17961 -1;16790 -1;18113 -1;21660 -1;21893 -1;16787 -1;2166\
    5 -1;18118 -1;21902 -1;18296 -1;22270 -1;22261 -1;24266 -1;21758 -1;21837 -1;21848 -1;2249\
    2 -1;24515 -1;24672 -1;24753 -1;24853 -1;24513 -1;24755 -1;24674 -1;24855 -1;24884 -1;2498\
    3 -1;24985 -1;25053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04745 R001.0381;16184 R001.0382;16719 R001.0383;16721 R001.0384;17961 R001.0385;16790 R001.038\
    6;18113 R001.0387;21660 R001.0388;21893 R001.0389;16787 R001.0390;21665 R001.0391;18118 R001.0\
    392;21902 R001.0393;18296 R001.0455;22270 R001.0395;22261 R001.0396;24266 R001.0397;21758 R001\
    .0398;21837 R001.0399;21848 R001.0400;22492 R001.0401;24515 R001.0402;24672 R001.0403;24753 R0\
    01.0404;24853 R001.0405;24513 R001.0406;24755 R001.0407;24674 R001.0408;24855 R001.0409;24884 \
    R001.0456;24983 R001.0411;24985 R001.0412;25053 R001.0413"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04739 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1636105) 67108864, degreeTerms% "04739 1;04\
    744 -1;16219 -1;16719 -1;16871 -1;17961 -1;17985 -1;18113 -1;21813 -1;21893 -1;21639 -1;21\
    665 -1;21820 -1;21902 -1;22180 -1;22270 -1;24235 -1;24266 -1;18068 -1;21837 -1;18837 -1;22\
    492 -1;24645 -1;24672 -1;24798 -1;24853 -1;24710 -1;24755 -1;24800 -1;24855 -1;24928 -1;24\
    983 -1;25015 -1;25053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04744 R001.0381;16219 R001.0414;16719 R001.0383;16871 R001.0415;17961 R001.0385;17985 R001.044\
    9;18113 R001.0387;21813 R001.0450;21893 R001.0389;21639 R001.0418;21665 R001.0391;21820 R001.0\
    463;21902 R001.0393;22180 R001.0420;22270 R001.0395;24235 R001.0421;24266 R001.0397;18068 R001\
    .0422;21837 R001.0399;18837 R001.0423;22492 R001.0401;24645 R001.0424;24672 R001.0403;24798 R0\
    01.0425;24853 R001.0405;24710 R001.0426;24755 R001.0407;24800 R001.0427;24855 R001.0409;24928 \
    R001.0428;24983 R001.0411;25015 R001.0429;25053 R001.0413"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04739 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (168331) 67108864, degreeTerms% "04739 1;04743 -\
    1;16229 -1;16721 -1;16871 -1;17961 -1;21636 -1;21660 -1;21813 -1;21893 -1;17989 -1;18118 -1;21\
    820 -1;21902 -1;22171 -1;22261 -1;24235 -1;24266 -1;18077 -1;21848 -1;18837 -1;22492 -1;24708 \
    -1;24753 -1;24798 -1;24853 -1;24647 -1;24674 -1;24800 -1;24855 -1;24930 -1;24985 -1;25015 -1;2\
    5053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04743 R001.0381;16229 R001.0430;16721 R001.0384;16871 R001.0415;17961 R001.0385;21636 R001.043\
    1;21660 R001.0388;21813 R001.0450;21893 R001.0389;17989 R001.0464;18118 R001.0392;21820 R001.0\
    463;21902 R001.0393;22171 R001.0433;22261 R001.0396;24235 R001.0421;24266 R001.0397;18077 R001\
    .0434;21848 R001.0400;18837 R001.0423;22492 R001.0401;24708 R001.0435;24753 R001.0404;24798 R0\
    01.0425;24853 R001.0405;24647 R001.0436;24674 R001.0408;24800 R001.0427;24855 R001.0409;24930 \
    R001.0437;24985 R001.0412;25015 R001.0429;25053 R001.0413"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04739 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (2934019) 67108864, degreeTerms% "04739 1;04\
    742 -1;16693 -1;16790 -1;17985 -1;18113 -1;21636 -1;21660 -1;21813 -1;21893 -1;18214 -1;18\
    296 -1;22180 -1;22270 -1;22171 -1;22261 -1;24235 -1;24266 -1;24479 -1;24515 -1;24645 -1;24\
    672 -1;24708 -1;24753 -1;24798 -1;24853 -1;24867 -1;24884 -1;24928 -1;24983 -1;24930 -1;24\
    985 -1;25015 -1;25053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04742 R001.0381;16693 R001.0438;16790 R001.0386;17985 R001.0449;18113 R001.0387;21636 R001.043\
    1;21660 R001.0388;21813 R001.0450;21893 R001.0389;18214 R001.0457;18296 R001.0455;22180 R001.0\
    420;22270 R001.0395;22171 R001.0433;22261 R001.0396;24235 R001.0421;24266 R001.0397;24479 R001\
    .0440;24515 R001.0402;24645 R001.0424;24672 R001.0403;24708 R001.0435;24753 R001.0404;24798 R0\
    01.0425;24853 R001.0405;24867 R001.0458;24884 R001.0456;24928 R001.0428;24983 R001.0411;24930 \
    R001.0437;24985 R001.0412;25015 R001.0429;25053 R001.0413"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04739 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (7367443) 67108864, degreeTerms% "04739 1;04\
    741 -1;16688 -1;16787 -1;21639 -1;21665 -1;17989 -1;18118 -1;21820 -1;21902 -1;18214 -1;18\
    296 -1;22180 -1;22270 -1;22171 -1;22261 -1;24235 -1;24266 -1;24476 -1;24513 -1;24710 -1;24\
    755 -1;24647 -1;24674 -1;24800 -1;24855 -1;24867 -1;24884 -1;24928 -1;24983 -1;24930 -1;24\
    985 -1;25015 -1;25053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04741 R001.0381;16688 R001.0442;16787 R001.0390;21639 R001.0418;21665 R001.0391;17989 R001.046\
    4;18118 R001.0392;21820 R001.0463;21902 R001.0393;18214 R001.0457;18296 R001.0455;22180 R001.0\
    420;22270 R001.0395;22171 R001.0433;22261 R001.0396;24235 R001.0421;24266 R001.0397;24476 R001\
    .0447;24513 R001.0406;24710 R001.0426;24755 R001.0407;24647 R001.0436;24674 R001.0408;24800 R0\
    01.0427;24855 R001.0409;24867 R001.0458;24884 R001.0456;24928 R001.0428;24983 R001.0411;24930 \
    R001.0437;24985 R001.0412;25015 R001.0429;25053 R001.0413"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04739 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-5350115) 33554432, degreeTerms% "04739 1;0\
    4740 -1;17922 -1;21758 -1;18068 -1;21837 -1;18077 -1;21848 -1;18837 -1;22492 -1;24479 -1;2\
    4515 -1;24645 -1;24672 -1;24708 -1;24753 -1;24798 -1;24853 -1;24476 -1;24513 -1;24710 -1;2\
    4755 -1;24647 -1;24674 -1;24800 -1;24855 -1;24867 -1;24884 -1;24928 -1;24983 -1;24930 -1;2\
    4985 -1;25015 -1;25053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04740 R001.0381;17922 R001.0444;21758 R001.0398;18068 R001.0422;21837 R001.0399;18077 R001.043\
    4;21848 R001.0400;18837 R001.0423;22492 R001.0401;24479 R001.0440;24515 R001.0402;24645 R001.0\
    424;24672 R001.0403;24708 R001.0435;24753 R001.0404;24798 R001.0425;24853 R001.0405;24476 R001\
    .0447;24513 R001.0406;24710 R001.0426;24755 R001.0407;24647 R001.0436;24674 R001.0408;24800 R0\
    01.0427;24855 R001.0409;24867 R001.0458;24884 R001.0456;24928 R001.0428;24983 R001.0411;24930 \
    R001.0437;24985 R001.0412;25015 R001.0429;25053 R001.0413"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01098 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-349865) 2097152, degreeTerms% "01098 1;01100 -\
    1;04750 -1;05161 -2;05872 -1;07090 -2;08294 -2;08592 -2;08799 -2;09798 -1;10026 -2;10213 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01100 P002.0645;04750 P001.0633;05161 P001.0611;05161 P001.0626;05872 R001.0459;07090 P001.063\
    4;08294 R001.0460;08592 P001.0628;08799 P001.0616;07090 P001.0635;08592 P001.0619;08294 R001.0\
    461;08799 P001.0620;09798 P002.0647;10026 P001.0623;10026 P001.0632;10213 P001.0624"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04016


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01098 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-712999) 16777216, degreeTerms% "01098 1;01104 -\
    1;03946 -1;05161 -1;04253 -1;05872 -1;05456 -1;08294 -1;06314 -2;08799 -2;06007 -1;08592 -1;09\
    588 -1;10026 -1;09741 -1;10213 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01104 P002.0645;03946 P001.0609;04253 R001.0462;05161 P001.0611;05872 R001.0459;05456 P002.064\
    6;06314 P001.0614;08294 R001.0460;08799 P001.0616;06007 P001.0617;06314 P001.0618;08592 P001.0\
    619;08799 P001.0620;09588 P001.0621;09741 P001.0622;10026 P001.0623;10213 P001.0624"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01098 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-712999) 16777216, degreeTerms% "01098 1;01104 -\
    1;03946 -1;05161 -1;04253 -1;05872 -1;06007 -1;08592 -1;06314 -2;08799 -2;05456 -1;08294 -1;09\
    588 -1;10026 -1;09741 -1;10213 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01104 P002.0645;03946 P001.0609;04253 R001.0462;05161 P001.0611;05872 R001.0459;05456 P002.064\
    6;06314 P001.0614;08294 R001.0460;08799 P001.0616;06007 P001.0617;06314 P001.0618;08592 P001.0\
    619;08799 P001.0620;09588 P001.0621;09741 P001.0622;10026 P001.0623;10213 P001.0624"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01098 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (2138491) 67108864, degreeTerms% "01098 1;01099 -\
    1;04958 -1;07090 -1;05456 -1;08294 -1;06007 -1;08592 -1;06314 -1;08799 -1;09502 -1;09798 -1;09\
    588 -2;10026 -2;09741 -1;10213 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01099 P002.0645;04958 P002.0649;05456 P002.0646;06007 P001.0627;06314 P001.0614;07090 P001.063\
    4;08294 R001.0460;08592 P001.0628;08799 P001.0616;09502 P002.0643;09588 P001.0621;09588 P002.0\
    642;09741 P001.0622;09798 P002.0647;10026 P001.0623;10026 P001.0632;10213 P001.0624"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01098 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (2138491) 67108864, degreeTerms% "01098 1;01099 -\
    1;04958 -1;07090 -1;06007 -1;08592 -1;05456 -1;08294 -1;06314 -1;08799 -1;09502 -1;09798 -1;09\
    588 -2;10026 -2;09741 -1;10213 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01099 P002.0645;04958 P002.0649;05456 P002.0646;06007 P001.0627;06314 P001.0614;07090 P001.063\
    4;08294 R001.0460;08592 P001.0628;08799 P001.0616;09502 P002.0643;09588 P001.0621;09588 P002.0\
    642;09741 P001.0622;09798 P002.0647;10026 P001.0623;10026 P001.0632;10213 P001.0624"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04746 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1000209) 8388608, degreeTerms% "04746 1;04750 -\
    1;16185 -1;16720 -2;17962 -1;16789 -2;18115 -2;21662 -2;21896 -2;18297 -1;22264 -2;24267 -1;21\
    759 -1;21839 -2;22493 -1;24514 -2;24673 -2;24754 -2;24854 -2;24885 -1;24984 -2;25054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04750 R001.0445;16185 R001.0382;16720 R001.0383;16720 R001.0384;17962 R001.0385;16789 R001.038\
    6;18115 R001.0387;21662 R001.0388;21896 R001.0389;16789 R001.0390;21662 R001.0391;18115 R001.0\
    392;21896 R001.0393;18297 R001.0394;22264 R001.0395;22264 R001.0396;24267 R001.0397;21759 R001\
    .0398;21839 R001.0399;21839 R001.0400;22493 R001.0401;24514 R001.0402;24673 R001.0403;24754 R0\
    01.0404;24854 R001.0405;24514 R001.0406;24754 R001.0407;24673 R001.0408;24854 R001.0409;24885 \
    R001.0410;24984 R001.0411;24984 R001.0412;25054 R001.0413"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04746 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1609943) 16777216, degreeTerms% "04746 1;04749 \
    -1;16223 -1;16720 -1;16872 -1;17962 -1;17987 -1;18115 -1;21816 -2;21896 -2;21637 -1;21662 -1;2\
    2174 -1;22264 -1;24236 -1;24267 -1;18070 -1;21839 -1;18838 -1;22493 -1;24646 -1;24673 -1;2479\
    9 -2;24854 -2;24709 -1;24754 -1;24929 -1;24984 -1;25016 -1;25054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04749 R001.0445;16223 R001.0414;16720 R001.0383;16872 R001.0415;17962 R001.0385;17987 R001.044\
    9;18115 R001.0387;21816 R001.0450;21896 R001.0389;21637 R001.0418;21662 R001.0391;21816 R001.0\
    463;21896 R001.0393;22174 R001.0420;22264 R001.0395;24236 R001.0421;24267 R001.0397;18070 R001\
    .0422;21839 R001.0399;18838 R001.0423;22493 R001.0401;24646 R001.0424;24673 R001.0403;24799 R0\
    01.0425;24854 R001.0405;24709 R001.0426;24754 R001.0407;24799 R001.0427;24854 R001.0409;24929 \
    R001.0428;24984 R001.0411;25016 R001.0429;25054 R001.0413"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04746 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1609943) 16777216, degreeTerms% "04746 1;04749 \
    -1;16223 -1;16720 -1;16872 -1;17962 -1;21637 -1;21662 -1;21816 -2;21896 -2;17987 -1;18115 -1;2\
    2174 -1;22264 -1;24236 -1;24267 -1;18070 -1;21839 -1;18838 -1;22493 -1;24709 -1;24754 -1;2479\
    9 -2;24854 -2;24646 -1;24673 -1;24929 -1;24984 -1;25016 -1;25054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04749 R001.0445;16223 R001.0414;16720 R001.0383;16872 R001.0415;17962 R001.0385;17987 R001.044\
    9;18115 R001.0387;21816 R001.0450;21896 R001.0389;21637 R001.0418;21662 R001.0391;21816 R001.0\
    463;21896 R001.0393;22174 R001.0420;22264 R001.0395;24236 R001.0421;24267 R001.0397;18070 R001\
    .0422;21839 R001.0399;18838 R001.0423;22493 R001.0401;24646 R001.0424;24673 R001.0403;24799 R0\
    01.0425;24854 R001.0405;24709 R001.0426;24754 R001.0407;24799 R001.0427;24854 R001.0409;24929 \
    R001.0428;24984 R001.0411;25016 R001.0429;25054 R001.0413"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04746 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (4713275) 67108864, degreeTerms% "04746 1;04748 -\
    1;16690 -1;16789 -1;17987 -1;18115 -1;21637 -1;21662 -1;21816 -1;21896 -1;18215 -1;18297 -1;22\
    174 -2;22264 -2;24236 -1;24267 -1;24478 -1;24514 -1;24646 -1;24673 -1;24709 -1;24754 -1;24799 \
    -1;24854 -1;24868 -1;24885 -1;24929 -2;24984 -2;25016 -1;25054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04748 R001.0445;16690 R001.0438;16789 R001.0386;17987 R001.0449;18115 R001.0387;21637 R001.043\
    1;21662 R001.0388;21816 R001.0450;21896 R001.0389;18215 R001.0439;18297 R001.0394;22174 R001.0\
    420;22264 R001.0395;22174 R001.0433;22264 R001.0396;24236 R001.0421;24267 R001.0397;24478 R001\
    .0440;24514 R001.0402;24646 R001.0424;24673 R001.0403;24709 R001.0435;24754 R001.0404;24799 R0\
    01.0425;24854 R001.0405;24868 R001.0441;24885 R001.0410;24929 R001.0428;24984 R001.0411;24929 \
    R001.0437;24984 R001.0412;25016 R001.0429;25054 R001.0413"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04746 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (4713275) 67108864, degreeTerms% "04746 1;04748 -\
    1;16690 -1;16789 -1;21637 -1;21662 -1;17987 -1;18115 -1;21816 -1;21896 -1;18215 -1;18297 -1;22\
    174 -2;22264 -2;24236 -1;24267 -1;24478 -1;24514 -1;24709 -1;24754 -1;24646 -1;24673 -1;24799 \
    -1;24854 -1;24868 -1;24885 -1;24929 -2;24984 -2;25016 -1;25054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04748 R001.0445;16690 R001.0438;16789 R001.0386;17987 R001.0449;18115 R001.0387;21637 R001.043\
    1;21662 R001.0388;21816 R001.0450;21896 R001.0389;18215 R001.0439;18297 R001.0394;22174 R001.0\
    420;22264 R001.0395;22174 R001.0433;22264 R001.0396;24236 R001.0421;24267 R001.0397;24478 R001\
    .0440;24514 R001.0402;24646 R001.0424;24673 R001.0403;24709 R001.0435;24754 R001.0404;24799 R0\
    01.0425;24854 R001.0405;24868 R001.0441;24885 R001.0410;24929 R001.0428;24984 R001.0411;24929 \
    R001.0437;24984 R001.0412;25016 R001.0429;25054 R001.0413"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04746 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1226061) 67108864, degreeTerms% "04746 1;04747 \
    -1;17923 -1;21759 -1;18070 -2;21839 -2;18838 -1;22493 -1;24478 -2;24514 -2;24646 -2;24673 -2;2\
    4709 -2;24754 -2;24799 -2;24854 -2;24868 -1;24885 -1;24929 -2;24984 -2;25016 -1;25054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04747 R001.0445;17923 R001.0444;21759 R001.0398;18070 R001.0422;21839 R001.0399;18070 R001.043\
    4;21839 R001.0400;18838 R001.0423;22493 R001.0401;24478 R001.0440;24514 R001.0402;24646 R001.0\
    424;24673 R001.0403;24709 R001.0435;24754 R001.0404;24799 R001.0425;24854 R001.0405;24478 R001\
    .0447;24514 R001.0406;24709 R001.0426;24754 R001.0407;24646 R001.0436;24673 R001.0408;24799 R0\
    01.0427;24854 R001.0409;24868 R001.0441;24885 R001.0410;24929 R001.0428;24984 R001.0411;24929 \
    R001.0437;24984 R001.0412;25016 R001.0429;25054 R001.0413"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00412 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1220425) 33554432, degreeTerms% "00412 1;0041\
    9 -1;00954 -1;02434 -1;01632 -2;02941 -2;02369 -1;03476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00419 P001.0481;00954 P001.0523;01632 P001.0524;01632 P001.0525;02369 P001.0526;02434 P001.057\
    7;02941 P001.0528;02941 P001.0570;03476 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00412 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4752029) 67108864, degreeTerms% "00412 1;0041\
    3 -1;01846 -1;02434 -1;02637 -2;02941 -2;03230 -1;03476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00413 P001.0481;01846 P001.0537;02434 P001.0577;02637 P001.0573;02941 P001.0528;02637 P001.053\
    6;02941 P001.0570;03230 P001.0534;03476 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00412 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-703055) 16777216, degreeTerms% "00412 1;00415 \
    -1;01254 -1;01632 -1;02637 -1;02941 -1;02161 -1;02369 -1;03230 -1;03476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00415 P001.0571;01254 P001.0572;01632 P001.0524;02161 P001.0532;02369 P001.0526;02637 P001.057\
    3;02941 P001.0528;03230 P001.0534;03476 P001.0530"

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
noncomputable def row13 : WeightedRow := ⟨mkRat (-703055) 16777216, degreeTerms% "00412 1;00415 \
    -1;01254 -1;01632 -1;02637 -1;02941 -1;02161 -1;02369 -1;03230 -1;03476 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01839 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-159163) 16777216, degreeTerms% "01839 1;01842 \
    -1;04756 -1;06073 -1;07134 -2;08661 -2;11946 -1;12023 -1;07251 -1;12377 -1;09910 -2;12677 -2;1\
    3110 -1;13322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01842 P002.0921;04756 P002.0938;06073 P002.0923;07134 P002.0939;08661 P002.0925;07134 P002.094\
    0;08661 P002.0927;11946 P002.0941;12023 P002.0929;07251 P002.0942;12377 P002.0931;09910 P002.0\
    943;12677 P002.0933;09910 P002.0944;12677 P002.0935;13110 P002.0945;13322 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01839 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-272495) 33554432, degreeTerms% "01839 1;01846 \
    -1;04495 -1;06073 -1;06211 -2;08661 -2;09091 -1;12023 -1;12321 -1;12377 -1;12547 -2;12677 -2;1\
    2963 -1;13322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01846 P002.0921;04495 P002.0922;06073 P002.0923;06211 P002.0924;08661 P002.0925;06211 P002.092\
    6;08661 P002.0927;09091 P002.0928;12023 P002.0929;12321 P002.0930;12377 P002.0931;12547 P002.0\
    953;12677 P002.0933;12547 P002.0954;12677 P002.0935;12963 P002.0936;13322 P002.0937"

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

end EN.Certificate.ReplayDegreeRows.Rows04016
end
end

/- ENReplay.Batches.Degree.B0063 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04032


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01839 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (727639) 67108864, degreeTerms% "01839 1;0184\
    1 -1;05175 -1;07134 -1;06211 -1;08661 -1;08541 -1;11946 -1;09091 -1;12023 -1;09540 -1;0991\
    0 -1;12547 -1;12677 -1;12801 -1;13110 -1;12963 -1;13322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01841 P002.0946;05175 P002.0947;06211 P002.0924;07134 P002.0939;08661 P002.0925;08541 P002.094\
    8;09091 P002.0928;11946 P002.0941;12023 P002.0929;09540 P002.0949;12547 P002.0953;09910 P002.0\
    943;12677 P002.0933;12801 P002.0950;12963 P002.0936;13110 P002.0945;13322 P002.0937"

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
noncomputable def row1 : WeightedRow := ⟨mkRat (727639) 67108864, degreeTerms% "01839 1;0184\
    1 -1;05175 -1;07134 -1;06211 -1;08661 -1;08541 -1;11946 -1;09091 -1;12023 -1;09540 -1;0991\
    0 -1;12547 -1;12677 -1;12801 -1;13110 -1;12963 -1;13322 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01839 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-401633) 8388608, degreeTerms% "01839 1;0184\
    0 -1;06055 -1;07251 -1;12321 -1;12377 -1;09540 -2;09910 -2;12547 -2;12677 -2;12801 -1;1311\
    0 -1;12963 -1;13322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01840 P002.0921;06055 P002.0951;12321 P002.0930;07251 P002.0942;12377 P002.0931;09540 P002.094\
    9;12547 P002.0953;09910 P002.0943;12677 P002.0933;09540 P002.0952;12547 P002.0954;09910 P002.0\
    944;12677 P002.0935;12801 P002.0950;12963 P002.0936;13110 P002.0945;13322 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00944 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-213551) 33554432, degreeTerms% "00944 1;00954 -\
    1;03856 -1;04856 -1;04182 -2;05743 -2;04671 -1;06912 -1;04887 -1;07358 -1;05781 -2;07983 -2;06\
    942 -1;08199 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00954 P001.0523;03856 P001.0538;04182 P001.0539;04182 P001.0540;04671 P001.0541;04856 P001.057\
    8;05743 P001.0543;05743 P001.0574;06912 P001.0545;04887 P001.0601;05781 P001.0547;05781 P001.0\
    575;06942 P001.0549;07358 P001.0550;07983 P001.0551;07983 P001.0552;08199 P001.0553"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00944 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (2895153) 67108864, degreeTerms% "00944 1;00946 -\
    1;04755 -1;04856 -1;05542 -2;05743 -2;06712 -1;06912 -1;07248 -1;07358 -1;07783 -2;07983 -2;08\
    109 -1;08199 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00946 P001.0523;04755 P001.0567;04856 P001.0578;05542 P001.0556;05743 P001.0543;05542 P001.056\
    3;05743 P001.0574;06712 P001.0557;06912 P001.0545;07248 P001.0568;07358 P001.0550;07783 P001.0\
    560;07983 P001.0551;07783 P001.0565;07983 P001.0552;08109 P001.0561;08199 P001.0553"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00944 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-71787) 67108864, degreeTerms% "00944 1;0094\
    9 -1;04025 -1;04182 -1;05542 -1;05743 -1;04598 -1;04671 -1;06712 -1;06912 -1;05617 -1;0578\
    1 -1;07783 -1;07983 -1;06742 -1;06942 -1;08109 -1;08199 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00949 P001.0576;04025 P001.0554;04182 P001.0539;04598 P001.0555;04671 P001.0541;05542 P001.055\
    6;05743 P001.0543;06712 P001.0557;06912 P001.0545;05617 P001.0558;05781 P001.0547;06742 P001.0\
    559;06942 P001.0549;07783 P001.0560;07983 P001.0551;08109 P001.0561;08199 P001.0553"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-71787) 67108864, degreeTerms% "00944 1;0094\
    9 -1;04025 -1;04182 -1;05542 -1;05743 -1;04598 -1;04671 -1;06712 -1;06912 -1;05617 -1;0578\
    1 -1;07783 -1;07983 -1;06742 -1;06942 -1;08109 -1;08199 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00944 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3811107) 67108864, degreeTerms% "00944 1;00945 \
    -1;04817 -1;04887 -1;07248 -1;07358 -1;05617 -2;05781 -2;07783 -2;07983 -2;06742 -1;06942 -1;0\
    8109 -1;08199 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00945 P001.0523;04817 P001.0579;04887 P001.0601;05617 P001.0558;05781 P001.0547;05617 P001.056\
    4;05781 P001.0575;06742 P001.0559;06942 P001.0549;07248 P001.0568;07358 P001.0550;07783 P001.0\
    560;07983 P001.0551;07783 P001.0565;07983 P001.0552;08109 P001.0561;08199 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04751 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1458969) 33554432, degreeTerms% "04751 1;04756 \
    -1;16186 -1;16744 -1;16797 -2;18155 -2;21667 -1;21989 -1;16821 -1;21715 -1;18315 -2;22290 -2;2\
    2413 -1;24373 -1;24132 -1;24175 -1;24525 -2;24811 -2;25094 -1;25339 -1;24578 -1;25210 -1;2495\
    0 -2;25408 -2;25467 -1;25570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04756 R001.0465;16186 R001.0466;16744 R001.0467;16797 R001.0468;18155 R001.0469;16797 R001.047\
    0;18155 R001.0471;21667 R001.0472;21989 R001.0473;16821 R001.0474;21715 R001.0475;18315 R001.0\
    476;22290 R001.0477;18315 R001.0478;22290 R001.0479;22413 R001.0480;24373 R001.0481;24132 R001\
    .0482;24175 R001.0483;24525 R001.0484;24811 R001.0485;24525 R001.0486;24811 R001.0487;25094 R0\
    01.0488;25339 R001.0489;24578 R001.0490;25210 R001.0491;24950 R001.0492;25408 R001.0493;24950 \
    R001.0494;25408 R001.0495;25467 R001.0496;25570 R001.0497"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04751 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (431903) 16777216, degreeTerms% "04751 1;0475\
    5 -1;16398 -1;16744 -1;18019 -2;18155 -2;21927 -1;21989 -1;21692 -1;21715 -1;22190 -2;2229\
    0 -2;24325 -1;24373 -1;22079 -1;24175 -1;24756 -2;24811 -2;25310 -1;25339 -1;25164 -1;2521\
    0 -1;25372 -2;25408 -2;25512 -1;25570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04755 R001.0465;16398 R001.0498;16744 R001.0467;18019 R001.0499;18155 R001.0469;18019 R001.050\
    0;18155 R001.0471;21927 R001.0501;21989 R001.0473;21692 R001.0502;21715 R001.0475;22190 R001.0\
    503;22290 R001.0477;22190 R001.0504;22290 R001.0479;24325 R001.0505;24373 R001.0481;22079 R001\
    .0506;24175 R001.0483;24756 R001.0507;24811 R001.0485;24756 R001.0508;24811 R001.0487;25310 R0\
    01.0509;25339 R001.0489;25164 R001.0510;25210 R001.0491;25372 R001.0511;25408 R001.0493;25372 \
    R001.0512;25408 R001.0495;25512 R001.0513;25570 R001.0497"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04751 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (846993) 33554432, degreeTerms% "04751 1;04754 -\
    1;16701 -1;16797 -1;18019 -1;18155 -1;21643 -1;21667 -1;21927 -1;21989 -1;18224 -1;18315 -1;22\
    190 -1;22290 -1;22335 -1;22413 -1;24325 -1;24373 -1;24488 -1;24525 -1;24756 -1;24811 -1;25055 \
    -1;25094 -1;25310 -1;25339 -1;24895 -1;24950 -1;25372 -1;25408 -1;25438 -1;25467 -1;25512 -1;2\
    5570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04754 R001.0514;16701 R001.0515;16797 R001.0468;18019 R001.0499;18155 R001.0469;21643 R001.051\
    6;21667 R001.0472;21927 R001.0501;21989 R001.0473;18224 R001.0517;18315 R001.0476;22190 R001.0\
    503;22290 R001.0477;22335 R001.0518;22413 R001.0480;24325 R001.0505;24373 R001.0481;24488 R001\
    .0519;24525 R001.0484;24756 R001.0507;24811 R001.0485;25055 R001.0520;25094 R001.0488;25310 R0\
    01.0509;25339 R001.0489;24895 R001.0521;24950 R001.0492;25372 R001.0511;25408 R001.0493;25438 \
    R001.0522;25467 R001.0496;25512 R001.0513;25570 R001.0497"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (846993) 33554432, degreeTerms% "04751 1;04754 -\
    1;16701 -1;16797 -1;18019 -1;18155 -1;21643 -1;21667 -1;21927 -1;21989 -1;18224 -1;18315 -1;22\
    190 -1;22290 -1;22335 -1;22413 -1;24325 -1;24373 -1;24488 -1;24525 -1;24756 -1;24811 -1;25055 \
    -1;25094 -1;25310 -1;25339 -1;24895 -1;24950 -1;25372 -1;25408 -1;25438 -1;25467 -1;25512 -1;2\
    5570 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04751 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2991329) 67108864, degreeTerms% "04751 1;0\
    4753 -1;16729 -1;16821 -1;21692 -1;21715 -1;18224 -2;18315 -2;22190 -2;22290 -2;22335 -1;2\
    2413 -1;24325 -1;24373 -1;24549 -1;24578 -1;25164 -1;25210 -1;24895 -2;24950 -2;25372 -2;2\
    5408 -2;25438 -1;25467 -1;25512 -1;25570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04753 R001.0465;16729 R001.0523;16821 R001.0474;21692 R001.0502;21715 R001.0475;18224 R001.051\
    7;18315 R001.0476;22190 R001.0503;22290 R001.0477;18224 R001.0524;18315 R001.0478;22190 R001.0\
    504;22290 R001.0479;22335 R001.0518;22413 R001.0480;24325 R001.0505;24373 R001.0481;24549 R001\
    .0525;24578 R001.0490;25164 R001.0510;25210 R001.0491;24895 R001.0521;24950 R001.0492;25372 R0\
    01.0511;25408 R001.0493;24895 R001.0526;24950 R001.0494;25372 R001.0512;25408 R001.0495;25438 \
    R001.0522;25467 R001.0496;25512 R001.0513;25570 R001.0497"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04751 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5304849) 67108864, degreeTerms% "04751 1;0\
    4752 -1;21752 -1;24132 -1;22079 -1;24175 -1;24488 -2;24525 -2;24756 -2;24811 -2;25055 -1;2\
    5094 -1;25310 -1;25339 -1;24549 -1;24578 -1;25164 -1;25210 -1;24895 -2;24950 -2;25372 -2;2\
    5408 -2;25438 -1;25467 -1;25512 -1;25570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04752 R001.0465;21752 R001.0527;24132 R001.0482;22079 R001.0506;24175 R001.0483;24488 R001.051\
    9;24525 R001.0484;24756 R001.0507;24811 R001.0485;24488 R001.0528;24525 R001.0486;24756 R001.0\
    508;24811 R001.0487;25055 R001.0520;25094 R001.0488;25310 R001.0509;25339 R001.0489;24549 R001\
    .0525;24578 R001.0490;25164 R001.0510;25210 R001.0491;24895 R001.0521;24950 R001.0492;25372 R0\
    01.0511;25408 R001.0493;24895 R001.0526;24950 R001.0494;25372 R001.0512;25408 R001.0495;25438 \
    R001.0522;25467 R001.0496;25512 R001.0513;25570 R001.0497"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00349 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (306733) 16777216, degreeTerms% "00349 1;00359 -\
    1;00921 -1;02447 -1;01495 -1;02836 -1;01573 -1;02955 -1;02320 -1;03388 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00359 P001.0481;00921 P001.0523;01495 P001.0524;01573 P001.0525;02320 P001.0526;02447 P001.052\
    7;02836 P001.0528;02955 P001.0529;03388 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00349 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-382363) 67108864, degreeTerms% "00349 1;00350 \
    -1;01883 -1;02447 -1;02582 -1;02836 -1;02658 -1;02955 -1;03142 -1;03388 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00350 P001.0481;01883 P001.0537;02447 P001.0527;02582 P001.0573;02836 P001.0528;02658 P001.053\
    6;02955 P001.0529;03142 P001.0534;03388 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04048


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00349 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-162499) 67108864, degreeTerms% "00349 1;00355 -\
    1;01157 -1;01495 -1;02582 -1;02836 -1;02081 -1;02320 -1;03142 -1;03388 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00355 P001.0481;01157 P001.0572;01495 P001.0524;02081 P001.0532;02320 P001.0526;02582 P001.057\
    3;02836 P001.0528;03142 P001.0534;03388 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00349 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2220555) 67108864, degreeTerms% "00349 1;00352 \
    -1;01199 -1;01573 -1;02658 -1;02955 -1;02081 -1;02320 -1;03142 -1;03388 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00352 P001.0481;01199 P001.0535;01573 P001.0525;02081 P001.0532;02320 P001.0526;02658 P001.053\
    6;02955 P001.0529;03142 P001.0534;03388 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01874 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2005821) 67108864, degreeTerms% "01874 1;01878 \
    -1;04763 -1;06092 -1;07108 -1;08682 -1;07141 -1;08696 -1;11957 -1;12047 -1;07232 -1;12347 -1;0\
    9819 -1;12606 -1;09917 -1;12684 -1;13074 -1;13335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01878 P002.0921;04763 P002.0938;06092 P002.0923;07108 P002.0939;08682 P002.0925;07141 P002.094\
    0;08696 P002.0927;11957 P002.0941;12047 P002.0929;07232 P002.0942;12347 P002.0931;09819 P002.0\
    943;12606 P002.0933;09917 P002.0944;12684 P002.0935;13074 P002.0945;13335 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01874 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4777749) 67108864, degreeTerms% "01874 1;01883 \
    -1;04507 -1;06092 -1;06232 -1;08682 -1;06253 -1;08696 -1;09114 -1;12047 -1;12297 -1;12347 -1;1\
    2527 -1;12606 -1;12555 -1;12684 -1;12976 -1;13335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01883 P002.0921;04507 P002.0922;06092 P002.0923;06232 P002.0924;08682 P002.0925;06253 P002.092\
    6;08696 P002.0927;09114 P002.0928;12047 P002.0929;12297 P002.0955;12347 P002.0931;12527 P002.0\
    932;12606 P002.0933;12555 P002.0934;12684 P002.0935;12976 P002.0936;13335 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01874 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (475251) 67108864, degreeTerms% "01874 1;0187\
    7 -1;05091 -1;07108 -1;06232 -1;08682 -1;08559 -1;11957 -1;09114 -1;12047 -1;09519 -1;0981\
    9 -1;12527 -1;12606 -1;12765 -1;13074 -1;12976 -1;13335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01877 P002.0921;05091 P002.0947;06232 P002.0924;07108 P002.0939;08682 P002.0925;08559 P002.094\
    8;09114 P002.0928;11957 P002.0941;12047 P002.0929;09519 P002.0949;12527 P002.0932;09819 P002.0\
    943;12606 P002.0933;12765 P002.0950;12976 P002.0936;13074 P002.0945;13335 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01874 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-665013) 67108864, degreeTerms% "01874 1;01876 -\
    1;05189 -1;07141 -1;06253 -1;08696 -1;08559 -1;11957 -1;09114 -1;12047 -1;09547 -1;09917 -1;12\
    555 -1;12684 -1;12765 -1;13074 -1;12976 -1;13335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01876 P002.0921;05189 P002.0956;06253 P002.0926;07141 P002.0940;08696 P002.0927;08559 P002.094\
    8;09114 P002.0928;11957 P002.0941;12047 P002.0929;09547 P002.0952;12555 P002.0934;09917 P002.0\
    944;12684 P002.0935;12765 P002.0950;12976 P002.0936;13074 P002.0945;13335 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01874 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1151273) 16777216, degreeTerms% "01874 1;01875 \
    -1;06042 -1;07232 -1;12297 -1;12347 -1;09519 -1;09819 -1;12527 -1;12606 -1;09547 -1;09917 -1;1\
    2555 -1;12684 -1;12765 -1;13074 -1;12976 -1;13335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01875 P002.0921;06042 P002.0951;12297 P002.0955;07232 P002.0942;12347 P002.0931;09519 P002.094\
    9;12527 P002.0932;09819 P002.0943;12606 P002.0933;09547 P002.0952;12555 P002.0934;09917 P002.0\
    944;12684 P002.0935;12765 P002.0950;12976 P002.0936;13074 P002.0945;13335 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00907 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (125569) 16777216, degreeTerms% "00907 1;0092\
    1 -1;03845 -1;04861 -1;04140 -1;05701 -1;04163 -1;05749 -1;04654 -1;06870 -1;04869 -1;0733\
    8 -1;05713 -1;07925 -1;05753 -1;07957 -1;06876 -1;08170 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00921 P001.0523;03845 P001.0538;04140 P001.0539;04163 P001.0540;04654 P001.0541;04861 P001.054\
    2;05701 P001.0543;05749 P001.0544;06870 P001.0545;04869 P001.0546;05713 P001.0547;05753 P001.0\
    548;06876 P001.0549;07338 P001.0550;07925 P001.0551;07957 P001.0552;08170 P001.0553"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00907 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (343887) 16777216, degreeTerms% "00907 1;0090\
    9 -1;04762 -1;04861 -1;05500 -1;05701 -1;05549 -1;05749 -1;06670 -1;06870 -1;07228 -1;0733\
    8 -1;07725 -1;07925 -1;07757 -1;07957 -1;08080 -1;08170 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00909 P001.0523;04762 P001.0567;04861 P001.0542;05500 P001.0556;05701 P001.0543;05549 P001.056\
    3;05749 P001.0544;06670 P001.0557;06870 P001.0545;07228 P001.0568;07338 P001.0550;07725 P001.0\
    560;07925 P001.0551;07757 P001.0565;07957 P001.0552;08080 P001.0561;08170 P001.0553"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00907 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-657251) 33554432, degreeTerms% "00907 1;00916 -\
    1;03981 -1;04140 -1;05500 -1;05701 -1;04573 -1;04654 -1;06670 -1;06870 -1;05512 -1;05713 -1;07\
    725 -1;07925 -1;06676 -1;06876 -1;08080 -1;08170 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00916 P001.0523;03981 P001.0554;04140 P001.0539;04573 P001.0555;04654 P001.0541;05500 P001.055\
    6;05701 P001.0543;06670 P001.0557;06870 P001.0545;05512 P001.0558;05713 P001.0547;06676 P001.0\
    559;06876 P001.0549;07725 P001.0560;07925 P001.0551;08080 P001.0561;08170 P001.0553"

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00907 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (727809) 67108864, degreeTerms% "00907 1;00912 -\
    1;04006 -1;04163 -1;05549 -1;05749 -1;04573 -1;04654 -1;06670 -1;06870 -1;05589 -1;05753 -1;07\
    757 -1;07957 -1;06676 -1;06876 -1;08080 -1;08170 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00912 P001.0523;04006 P001.0562;04163 P001.0540;04573 P001.0555;04654 P001.0541;05549 P001.056\
    3;05749 P001.0544;06670 P001.0557;06870 P001.0545;05589 P001.0564;05753 P001.0548;06676 P001.0\
    559;06876 P001.0549;07757 P001.0565;07957 P001.0552;08080 P001.0561;08170 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00907 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3215541) 67108864, degreeTerms% "00907 1;0\
    0908 -1;04796 -1;04869 -1;07228 -1;07338 -1;05512 -1;05713 -1;07725 -1;07925 -1;05589 -1;0\
    5753 -1;07757 -1;07957 -1;06676 -1;06876 -1;08080 -1;08170 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00908 P001.0523;04796 P001.0579;04869 P001.0546;05512 P001.0558;05713 P001.0547;05589 P001.056\
    4;05753 P001.0548;06676 P001.0559;06876 P001.0549;07228 P001.0568;07338 P001.0550;07725 P001.0\
    560;07925 P001.0551;07757 P001.0565;07957 P001.0552;08080 P001.0561;08170 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04757 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-207465) 8388608, degreeTerms% "04757 1;04763 -\
    1;16187 -1;16745 -1;16792 -1;18156 -1;16798 -1;18158 -1;21668 -1;21991 -1;16817 -1;21709 -1;18\
    300 -1;22273 -1;18316 -1;22291 -1;22406 -1;24374 -1;24134 -1;24179 -1;24518 -1;24812 -1;24526 \
    -1;24813 -1;25095 -1;25340 -1;24572 -1;25202 -1;24942 -1;25399 -1;24951 -1;25409 -1;25459 -1;2\
    5571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04763 R001.0465;16187 R001.0466;16745 R001.0467;16792 R001.0468;18156 R001.0469;16798 R001.047\
    0;18158 R001.0471;21668 R001.0472;21991 R001.0473;16817 R001.0474;21709 R001.0475;18300 R001.0\
    476;22273 R001.0477;18316 R001.0478;22291 R001.0479;22406 R001.0480;24374 R001.0481;24134 R001\
    .0529;24179 R001.0483;24518 R001.0484;24812 R001.0485;24526 R001.0530;24813 R001.0487;25095 R0\
    01.0488;25340 R001.0489;24572 R001.0490;25202 R001.0491;24942 R001.0492;25399 R001.0493;24951 \
    R001.0494;25409 R001.0495;25459 R001.0496;25571 R001.0497"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04757 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (152851) 67108864, degreeTerms% "04757 1;04762 -\
    1;16400 -1;16745 -1;18020 -1;18156 -1;18021 -1;18158 -1;21928 -1;21991 -1;21686 -1;21709 -1;22\
    182 -1;22273 -1;22191 -1;22291 -1;24326 -1;24374 -1;22084 -1;24179 -1;24757 -1;24812 -1;24758 \
    -1;24813 -1;25311 -1;25340 -1;25156 -1;25202 -1;25363 -1;25399 -1;25373 -1;25409 -1;25513 -1;2\
    5571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04762 R001.0465;16400 R001.0498;16745 R001.0467;18020 R001.0499;18156 R001.0469;18021 R001.050\
    0;18158 R001.0471;21928 R001.0501;21991 R001.0473;21686 R001.0502;21709 R001.0475;22182 R001.0\
    503;22273 R001.0477;22191 R001.0504;22291 R001.0479;24326 R001.0505;24374 R001.0481;22084 R001\
    .0506;24179 R001.0483;24757 R001.0507;24812 R001.0485;24758 R001.0508;24813 R001.0487;25311 R0\
    01.0509;25340 R001.0489;25156 R001.0510;25202 R001.0491;25363 R001.0511;25399 R001.0493;25373 \
    R001.0512;25409 R001.0495;25513 R001.0513;25571 R001.0497"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04757 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1088077) 67108864, degreeTerms% "04757 1;04\
    761 -1;16695 -1;16792 -1;18020 -1;18156 -1;21644 -1;21668 -1;21928 -1;21991 -1;18217 -1;18\
    300 -1;22182 -1;22273 -1;22328 -1;22406 -1;24326 -1;24374 -1;24481 -1;24518 -1;24757 -1;24\
    812 -1;25056 -1;25095 -1;25311 -1;25340 -1;24887 -1;24942 -1;25363 -1;25399 -1;25430 -1;25\
    459 -1;25513 -1;25571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04761 R001.0465;16695 R001.0515;16792 R001.0468;18020 R001.0499;18156 R001.0469;21644 R001.051\
    6;21668 R001.0472;21928 R001.0501;21991 R001.0473;18217 R001.0517;18300 R001.0476;22182 R001.0\
    503;22273 R001.0477;22328 R001.0518;22406 R001.0480;24326 R001.0505;24374 R001.0481;24481 R001\
    .0519;24518 R001.0484;24757 R001.0507;24812 R001.0485;25056 R001.0520;25095 R001.0488;25311 R0\
    01.0509;25340 R001.0489;24887 R001.0521;24942 R001.0492;25363 R001.0511;25399 R001.0493;25430 \
    R001.0522;25459 R001.0496;25513 R001.0513;25571 R001.0497"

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

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04757 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-19595) 33554432, degreeTerms% "04757 1;04760 -\
    1;16702 -1;16798 -1;18021 -1;18158 -1;21644 -1;21668 -1;21928 -1;21991 -1;18225 -1;18316 -1;22\
    191 -1;22291 -1;22328 -1;22406 -1;24326 -1;24374 -1;24490 -1;24526 -1;24758 -1;24813 -1;25056 \
    -1;25095 -1;25311 -1;25340 -1;24896 -1;24951 -1;25373 -1;25409 -1;25430 -1;25459 -1;25513 -1;2\
    5571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04760 R001.0465;16702 R001.0531;16798 R001.0470;18021 R001.0500;18158 R001.0471;21644 R001.051\
    6;21668 R001.0472;21928 R001.0501;21991 R001.0473;18225 R001.0524;18316 R001.0478;22191 R001.0\
    504;22291 R001.0479;22328 R001.0518;22406 R001.0480;24326 R001.0505;24374 R001.0481;24490 R001\
    .0528;24526 R001.0530;24758 R001.0508;24813 R001.0487;25056 R001.0520;25095 R001.0488;25311 R0\
    01.0509;25340 R001.0489;24896 R001.0526;24951 R001.0494;25373 R001.0512;25409 R001.0495;25430 \
    R001.0522;25459 R001.0496;25513 R001.0513;25571 R001.0497"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04064


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04757 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2053931) 67108864, degreeTerms% "04757 1;04\
    759 -1;16724 -1;16817 -1;21686 -1;21709 -1;18217 -1;18300 -1;22182 -1;22273 -1;18225 -1;18\
    316 -1;22191 -1;22291 -1;22328 -1;22406 -1;24326 -1;24374 -1;24545 -1;24572 -1;25156 -1;25\
    202 -1;24887 -1;24942 -1;25363 -1;25399 -1;24896 -1;24951 -1;25373 -1;25409 -1;25430 -1;25\
    459 -1;25513 -1;25571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04759 R001.0465;16724 R001.0523;16817 R001.0474;21686 R001.0502;21709 R001.0475;18217 R001.051\
    7;18300 R001.0476;22182 R001.0503;22273 R001.0477;18225 R001.0524;18316 R001.0478;22191 R001.0\
    504;22291 R001.0479;22328 R001.0518;22406 R001.0480;24326 R001.0505;24374 R001.0481;24545 R001\
    .0525;24572 R001.0490;25156 R001.0510;25202 R001.0491;24887 R001.0521;24942 R001.0492;25363 R0\
    01.0511;25399 R001.0493;24896 R001.0526;24951 R001.0494;25373 R001.0512;25409 R001.0495;25430 \
    R001.0522;25459 R001.0496;25513 R001.0513;25571 R001.0497"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04757 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4479981) 67108864, degreeTerms% "04757 1;04\
    758 -1;21756 -1;24134 -1;22084 -1;24179 -1;24481 -1;24518 -1;24757 -1;24812 -1;24490 -1;24\
    526 -1;24758 -1;24813 -1;25056 -1;25095 -1;25311 -1;25340 -1;24545 -1;24572 -1;25156 -1;25\
    202 -1;24887 -1;24942 -1;25363 -1;25399 -1;24896 -1;24951 -1;25373 -1;25409 -1;25430 -1;25\
    459 -1;25513 -1;25571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04758 R001.0465;21756 R001.0527;24134 R001.0529;22084 R001.0506;24179 R001.0483;24481 R001.051\
    9;24518 R001.0484;24757 R001.0507;24812 R001.0485;24490 R001.0528;24526 R001.0530;24758 R001.0\
    508;24813 R001.0487;25056 R001.0520;25095 R001.0488;25311 R001.0509;25340 R001.0489;24545 R001\
    .0525;24572 R001.0490;25156 R001.0510;25202 R001.0491;24887 R001.0521;24942 R001.0492;25363 R0\
    01.0511;25399 R001.0493;24896 R001.0526;24951 R001.0494;25373 R001.0512;25409 R001.0495;25430 \
    R001.0522;25459 R001.0496;25513 R001.0513;25571 R001.0497"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00958 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (153213) 16777216, degreeTerms% "00958 1;0096\
    6 -1;03861 -1;04872 -1;04187 -2;05755 -2;04675 -1;06918 -1;04869 -1;07363 -1;05753 -2;0798\
    9 -2;06917 -1;08204 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00966 P001.0523;03861 P001.0538;04187 P001.0539;04187 P001.0540;04675 P001.0541;04869 P001.057\
    8;05753 P001.0543;05753 P001.0574;06917 P001.0545;04872 P001.0601;05755 P001.0547;05755 P001.0\
    575;06918 P001.0549;07363 P001.0550;07989 P001.0551;07989 P001.0552;08204 P001.0553"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00958 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1227409) 67108864, degreeTerms% "00958 1;00959 -\
    1;04768 -1;04872 -1;05556 -2;05755 -2;06718 -1;06918 -1;07253 -1;07363 -1;07789 -2;07989 -2;08\
    114 -1;08204 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00959 P001.0523;04768 P001.0579;04872 P001.0601;05556 P001.0558;05755 P001.0547;05556 P001.056\
    4;05755 P001.0575;06718 P001.0559;06918 P001.0549;07253 P001.0568;07363 P001.0550;07789 P001.0\
    560;07989 P001.0551;07789 P001.0565;07989 P001.0552;08114 P001.0561;08204 P001.0553"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00958 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-6101) 4194304, degreeTerms% "00958 1;00962 -1;0\
    4031 -1;04187 -1;05556 -1;05755 -1;04603 -1;04675 -1;06718 -1;06918 -1;05554 -1;05753 -1;0778\
    9 -1;07989 -1;06717 -1;06917 -1;08114 -1;08204 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00962 P001.0576;04031 P001.0554;04187 P001.0539;04603 P001.0555;04675 P001.0541;05554 P001.055\
    6;05753 P001.0543;06717 P001.0557;06917 P001.0545;05556 P001.0558;05755 P001.0547;06718 P001.0\
    559;06918 P001.0549;07789 P001.0560;07989 P001.0551;08114 P001.0561;08204 P001.0553"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-6101) 4194304, degreeTerms% "00958 1;00962 -1;0\
    4031 -1;04187 -1;05556 -1;05755 -1;04603 -1;04675 -1;06718 -1;06918 -1;05554 -1;05753 -1;0778\
    9 -1;07989 -1;06717 -1;06917 -1;08114 -1;08204 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00958 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3435697) 67108864, degreeTerms% "00958 1;00960 \
    -1;04765 -1;04869 -1;07253 -1;07363 -1;05554 -2;05753 -2;07789 -2;07989 -2;06717 -1;06917 -1;0\
    8114 -1;08204 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00960 P001.0523;04765 P001.0567;04869 P001.0578;05554 P001.0556;05753 P001.0543;05554 P001.056\
    3;05753 P001.0574;06717 P001.0557;06917 P001.0545;07253 P001.0568;07363 P001.0550;07789 P001.0\
    560;07989 P001.0551;07789 P001.0565;07989 P001.0552;08114 P001.0561;08204 P001.0553"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04764 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-393273) 16777216, degreeTerms% "04764 1;04769 -\
    1;16188 -1;16747 -1;16799 -2;18159 -2;21669 -1;21992 -1;16823 -1;21717 -1;18317 -2;22292 -2;22\
    414 -1;24375 -1;24134 -1;24180 -1;24526 -2;24814 -2;25096 -1;25341 -1;24579 -1;25211 -1;24952 \
    -2;25410 -2;25468 -1;25572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04769 R001.0465;16188 R001.0466;16747 R001.0467;16799 R001.0468;18159 R001.0469;16799 R001.047\
    0;18159 R001.0471;21669 R001.0472;21992 R001.0473;16823 R001.0474;21717 R001.0475;18317 R001.0\
    476;22292 R001.0477;18317 R001.0478;22292 R001.0479;22414 R001.0480;24375 R001.0481;24134 R001\
    .0482;24180 R001.0483;24526 R001.0484;24814 R001.0485;24526 R001.0486;24814 R001.0487;25096 R0\
    01.0488;25341 R001.0489;24579 R001.0490;25211 R001.0491;24952 R001.0492;25410 R001.0493;24952 \
    R001.0494;25410 R001.0495;25468 R001.0496;25572 R001.0497"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04764 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1136407) 67108864, degreeTerms% "04764 1;04768 \
    -1;16401 -1;16747 -1;18022 -2;18159 -2;21929 -1;21992 -1;21693 -1;21717 -1;22192 -2;22292 -2;2\
    4327 -1;24375 -1;22082 -1;24180 -1;24759 -2;24814 -2;25312 -1;25341 -1;25165 -1;25211 -1;2537\
    4 -2;25410 -2;25514 -1;25572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04768 R001.0465;16401 R001.0498;16747 R001.0467;18022 R001.0499;18159 R001.0469;18022 R001.050\
    0;18159 R001.0471;21929 R001.0501;21992 R001.0473;21693 R001.0502;21717 R001.0475;22192 R001.0\
    503;22292 R001.0477;22192 R001.0504;22292 R001.0479;24327 R001.0505;24375 R001.0481;22082 R001\
    .0506;24180 R001.0483;24759 R001.0507;24814 R001.0485;24759 R001.0508;24814 R001.0487;25312 R0\
    01.0509;25341 R001.0489;25165 R001.0510;25211 R001.0491;25374 R001.0511;25410 R001.0493;25374 \
    R001.0512;25410 R001.0495;25514 R001.0513;25572 R001.0497"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04764 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (340627) 16777216, degreeTerms% "04764 1;0476\
    7 -1;16703 -1;16799 -1;18022 -1;18159 -1;21645 -1;21669 -1;21929 -1;21992 -1;18226 -1;1831\
    7 -1;22192 -1;22292 -1;22336 -1;22414 -1;24327 -1;24375 -1;24489 -1;24526 -1;24759 -1;2481\
    4 -1;25057 -1;25096 -1;25312 -1;25341 -1;24897 -1;24952 -1;25374 -1;25410 -1;25439 -1;2546\
    8 -1;25514 -1;25572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04767 R001.0514;16703 R001.0515;16799 R001.0468;18022 R001.0499;18159 R001.0469;21645 R001.051\
    6;21669 R001.0472;21929 R001.0501;21992 R001.0473;18226 R001.0517;18317 R001.0476;22192 R001.0\
    503;22292 R001.0477;22336 R001.0518;22414 R001.0480;24327 R001.0505;24375 R001.0481;24489 R001\
    .0519;24526 R001.0484;24759 R001.0507;24814 R001.0485;25057 R001.0520;25096 R001.0488;25312 R0\
    01.0509;25341 R001.0489;24897 R001.0521;24952 R001.0492;25374 R001.0511;25410 R001.0493;25439 \
    R001.0522;25468 R001.0496;25514 R001.0513;25572 R001.0497"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (340627) 16777216, degreeTerms% "04764 1;04767 -\
    1;16703 -1;16799 -1;18022 -1;18159 -1;21645 -1;21669 -1;21929 -1;21992 -1;18226 -1;18317 -1;22\
    192 -1;22292 -1;22336 -1;22414 -1;24327 -1;24375 -1;24489 -1;24526 -1;24759 -1;24814 -1;25057 \
    -1;25096 -1;25312 -1;25341 -1;24897 -1;24952 -1;25374 -1;25410 -1;25439 -1;25468 -1;25514 -1;2\
    5572 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04764 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2146013) 33554432, degreeTerms% "04764 1;0\
    4766 -1;16730 -1;16823 -1;21693 -1;21717 -1;18226 -2;18317 -2;22192 -2;22292 -2;22336 -1;2\
    2414 -1;24327 -1;24375 -1;24550 -1;24579 -1;25165 -1;25211 -1;24897 -2;24952 -2;25374 -2;2\
    5410 -2;25439 -1;25468 -1;25514 -1;25572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04766 R001.0465;16730 R001.0523;16823 R001.0474;21693 R001.0502;21717 R001.0475;18226 R001.051\
    7;18317 R001.0476;22192 R001.0503;22292 R001.0477;18226 R001.0524;18317 R001.0478;22192 R001.0\
    504;22292 R001.0479;22336 R001.0518;22414 R001.0480;24327 R001.0505;24375 R001.0481;24550 R001\
    .0532;24579 R001.0490;25165 R001.0510;25211 R001.0491;24897 R001.0521;24952 R001.0492;25374 R0\
    01.0511;25410 R001.0493;24897 R001.0526;24952 R001.0494;25374 R001.0512;25410 R001.0495;25439 \
    R001.0522;25468 R001.0496;25514 R001.0513;25572 R001.0497"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04764 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3877305) 67108864, degreeTerms% "04764 1;0\
    4765 -1;21754 -1;24134 -1;22082 -1;24180 -1;24489 -2;24526 -2;24759 -2;24814 -2;25057 -1;2\
    5096 -1;25312 -1;25341 -1;24550 -1;24579 -1;25165 -1;25211 -1;24897 -2;24952 -2;25374 -2;2\
    5410 -2;25439 -1;25468 -1;25514 -1;25572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04765 R001.0465;21754 R001.0527;24134 R001.0482;22082 R001.0506;24180 R001.0483;24489 R001.051\
    9;24526 R001.0484;24759 R001.0507;24814 R001.0485;24489 R001.0528;24526 R001.0486;24759 R001.0\
    508;24814 R001.0487;25057 R001.0520;25096 R001.0488;25312 R001.0509;25341 R001.0489;24550 R001\
    .0532;24579 R001.0490;25165 R001.0510;25211 R001.0491;24897 R001.0521;24952 R001.0492;25374 R0\
    01.0511;25410 R001.0493;24897 R001.0526;24952 R001.0494;25374 R001.0512;25410 R001.0495;25439 \
    R001.0522;25468 R001.0496;25514 R001.0513;25572 R001.0497"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01855 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-87061) 8388608, degreeTerms% "01855 1;0185\
    8 -1;04775 -1;06085 -1;07154 -2;08675 -2;11951 -1;12034 -1;07262 -1;12400 -1;09945 -2;1270\
    9 -2;13120 -1;13328 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01858 P002.0921;04775 P002.0938;06085 P002.0923;07154 P002.0939;08675 P002.0925;07154 P002.094\
    0;08675 P002.0927;11951 P002.0941;12034 P002.0929;07262 P002.0942;12400 P002.0931;09945 P002.0\
    943;12709 P002.0933;09945 P002.0944;12709 P002.0935;13120 P002.0945;13328 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01855 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1921885) 33554432, degreeTerms% "01855 1;0\
    1862 -1;04501 -1;06085 -1;06225 -2;08675 -2;09102 -1;12034 -1;12295 -1;12400 -1;12552 -2;1\
    2709 -2;12969 -1;13328 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01862 P002.0921;04501 P002.0922;06085 P002.0923;06225 P002.0924;08675 P002.0925;06225 P002.092\
    6;08675 P002.0927;09102 P002.0928;12034 P002.0929;12295 P002.0930;12400 P002.0931;12552 P002.0\
    953;12709 P002.0933;12552 P002.0954;12709 P002.0935;12969 P002.0936;13328 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01855 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-27869) 4194304, degreeTerms% "01855 1;0185\
    7 -1;05182 -1;07154 -1;06225 -1;08675 -1;08547 -1;11951 -1;09102 -1;12034 -1;09573 -1;0994\
    5 -1;12552 -1;12709 -1;12811 -1;13120 -1;12969 -1;13328 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01857 P002.0946;05182 P002.0947;06225 P002.0924;07154 P002.0939;08675 P002.0925;08547 P002.094\
    8;09102 P002.0928;11951 P002.0941;12034 P002.0929;09573 P002.0949;12552 P002.0953;09945 P002.0\
    943;12709 P002.0933;12811 P002.0950;12969 P002.0936;13120 P002.0945;13328 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04080


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01855 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-27869) 4194304, degreeTerms% "01855 1;01857 -1;\
    05182 -1;07154 -1;06225 -1;08675 -1;08547 -1;11951 -1;09102 -1;12034 -1;09573 -1;09945 -1;1255\
    2 -1;12709 -1;12811 -1;13120 -1;12969 -1;13328 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01857 P002.0946;05182 P002.0947;06225 P002.0924;07154 P002.0939;08675 P002.0925;08547 P002.094\
    8;09102 P002.0928;11951 P002.0941;12034 P002.0929;09573 P002.0949;12552 P002.0953;09945 P002.0\
    943;12709 P002.0933;12811 P002.0950;12969 P002.0936;13120 P002.0945;13328 P002.0937"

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

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01855 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2810809) 33554432, degreeTerms% "01855 1;01856 \
    -1;05991 -1;07262 -1;12295 -1;12400 -1;09573 -2;09945 -2;12552 -2;12709 -2;12811 -1;13120 -1;1\
    2969 -1;13328 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01856 P002.0921;05991 P002.0951;12295 P002.0930;07262 P002.0942;12400 P002.0931;09573 P002.094\
    9;12552 P002.0953;09945 P002.0943;12709 P002.0933;09573 P002.0952;12552 P002.0954;09945 P002.0\
    944;12709 P002.0935;12811 P002.0950;12969 P002.0936;13120 P002.0945;13328 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04770 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-347801) 67108864, degreeTerms% "04770 1;04775 -\
    1;16189 -1;16749 -1;16801 -2;18161 -2;21670 -1;21994 -1;16824 -1;21720 -1;18321 -2;22297 -2;22\
    416 -1;24379 -1;24133 -1;24177 -1;24529 -2;24818 -2;25099 -1;25345 -1;24582 -1;25216 -1;24957 \
    -2;25415 -2;25471 -1;25573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04775 R001.0465;16189 R001.0466;16749 R001.0467;16801 R001.0468;18161 R001.0469;16801 R001.047\
    0;18161 R001.0471;21670 R001.0472;21994 R001.0473;16824 R001.0474;21720 R001.0475;18321 R001.0\
    476;22297 R001.0477;18321 R001.0478;22297 R001.0479;22416 R001.0480;24379 R001.0481;24133 R001\
    .0482;24177 R001.0483;24529 R001.0484;24818 R001.0485;24529 R001.0486;24818 R001.0487;25099 R0\
    01.0488;25345 R001.0489;24582 R001.0490;25216 R001.0491;24957 R001.0492;25415 R001.0493;24957 \
    R001.0494;25415 R001.0495;25471 R001.0496;25573 R001.0497"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04770 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-331937) 16777216, degreeTerms% "04770 1;04774 -\
    1;16399 -1;16749 -1;18024 -2;18161 -2;21931 -1;21994 -1;21695 -1;21720 -1;22197 -2;22297 -2;24\
    331 -1;24379 -1;22081 -1;24177 -1;24763 -2;24818 -2;25316 -1;25345 -1;25170 -1;25216 -1;25379 \
    -2;25415 -2;25515 -1;25573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04774 R001.0465;16399 R001.0498;16749 R001.0467;18024 R001.0499;18161 R001.0469;18024 R001.050\
    0;18161 R001.0471;21931 R001.0501;21994 R001.0473;21695 R001.0502;21720 R001.0475;22197 R001.0\
    503;22297 R001.0477;22197 R001.0504;22297 R001.0479;24331 R001.0505;24379 R001.0481;22081 R001\
    .0506;24177 R001.0483;24763 R001.0507;24818 R001.0485;24763 R001.0508;24818 R001.0487;25316 R0\
    01.0509;25345 R001.0489;25170 R001.0510;25216 R001.0491;25379 R001.0511;25415 R001.0493;25379 \
    R001.0512;25415 R001.0495;25515 R001.0513;25573 R001.0497"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04770 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-7877) 2097152, degreeTerms% "04770 1;04773 \
    -1;16706 -1;16801 -1;18024 -1;18161 -1;21646 -1;21670 -1;21931 -1;21994 -1;18230 -1;18321 \
    -1;22197 -1;22297 -1;22338 -1;22416 -1;24331 -1;24379 -1;24494 -1;24529 -1;24763 -1;24818 \
    -1;25060 -1;25099 -1;25316 -1;25345 -1;24902 -1;24957 -1;25379 -1;25415 -1;25442 -1;25471 \
    -1;25515 -1;25573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04773 R001.0514;16706 R001.0515;16801 R001.0468;18024 R001.0499;18161 R001.0469;21646 R001.051\
    6;21670 R001.0472;21931 R001.0501;21994 R001.0473;18230 R001.0517;18321 R001.0476;22197 R001.0\
    503;22297 R001.0477;22338 R001.0518;22416 R001.0480;24331 R001.0505;24379 R001.0481;24494 R001\
    .0519;24529 R001.0484;24763 R001.0507;24818 R001.0485;25060 R001.0520;25099 R001.0488;25316 R0\
    01.0509;25345 R001.0489;24902 R001.0521;24957 R001.0492;25379 R001.0511;25415 R001.0493;25442 \
    R001.0522;25471 R001.0496;25515 R001.0513;25573 R001.0497"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-7877) 2097152, degreeTerms% "04770 1;04773 \
    -1;16706 -1;16801 -1;18024 -1;18161 -1;21646 -1;21670 -1;21931 -1;21994 -1;18230 -1;18321 \
    -1;22197 -1;22297 -1;22338 -1;22416 -1;24331 -1;24379 -1;24494 -1;24529 -1;24763 -1;24818 \
    -1;25060 -1;25099 -1;25316 -1;25345 -1;24902 -1;24957 -1;25379 -1;25415 -1;25442 -1;25471 \
    -1;25515 -1;25573 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04770 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1311727) 33554432, degreeTerms% "04770 1;04772 \
    -1;16731 -1;16824 -1;21695 -1;21720 -1;18230 -2;18321 -2;22197 -2;22297 -2;22338 -1;22416 -1;2\
    4331 -1;24379 -1;24553 -1;24582 -1;25170 -1;25216 -1;24902 -2;24957 -2;25379 -2;25415 -2;2544\
    2 -1;25471 -1;25515 -1;25573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04772 R001.0465;16731 R001.0523;16824 R001.0474;21695 R001.0502;21720 R001.0475;18230 R001.051\
    7;18321 R001.0476;22197 R001.0503;22297 R001.0477;18230 R001.0524;18321 R001.0478;22197 R001.0\
    504;22297 R001.0479;22338 R001.0518;22416 R001.0480;24331 R001.0505;24379 R001.0481;24553 R001\
    .0525;24582 R001.0490;25170 R001.0510;25216 R001.0491;24902 R001.0521;24957 R001.0492;25379 R0\
    01.0511;25415 R001.0493;24902 R001.0526;24957 R001.0494;25379 R001.0512;25415 R001.0495;25442 \
    R001.0522;25471 R001.0496;25515 R001.0513;25573 R001.0497"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨663, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04770 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1217667) 33554432, degreeTerms% "04770 1;04771 \
    -1;21753 -1;24133 -1;22081 -1;24177 -1;24494 -2;24529 -2;24763 -2;24818 -2;25060 -1;25099 -1;2\
    5316 -1;25345 -1;24553 -1;24582 -1;25170 -1;25216 -1;24902 -2;24957 -2;25379 -2;25415 -2;2544\
    2 -1;25471 -1;25515 -1;25573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04771 R001.0465;21753 R001.0527;24133 R001.0482;22081 R001.0506;24177 R001.0483;24494 R001.051\
    9;24529 R001.0484;24763 R001.0507;24818 R001.0485;24494 R001.0528;24529 R001.0486;24763 R001.0\
    508;24818 R001.0487;25060 R001.0520;25099 R001.0488;25316 R001.0509;25345 R001.0489;24553 R001\
    .0525;24582 R001.0490;25170 R001.0510;25216 R001.0491;24902 R001.0521;24957 R001.0492;25379 R0\
    01.0511;25415 R001.0493;24902 R001.0526;24957 R001.0494;25379 R001.0512;25415 R001.0495;25442 \
    R001.0522;25471 R001.0496;25515 R001.0513;25573 R001.0497"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00436 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1390747) 33554432, degreeTerms% "00436 1;00443 -\
    1;00982 -1;02491 -1;01652 -2;02996 -2;02384 -1;03504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00443 P001.0481;00982 P001.0523;01652 P001.0524;01652 P001.0525;02384 P001.0526;02491 P001.057\
    7;02996 P001.0528;02996 P001.0570;03504 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00436 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-114195) 16777216, degreeTerms% "00436 1;00437 -\
    1;01899 -1;02491 -1;02692 -2;02996 -2;03258 -1;03504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00437 P001.0481;01899 P001.0537;02491 P001.0577;02692 P001.0573;02996 P001.0528;02692 P001.053\
    6;02996 P001.0570;03258 P001.0534;03504 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00436 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (533707) 16777216, degreeTerms% "00436 1;00439 -\
    1;01229 -1;01652 -1;02692 -1;02996 -1;02177 -1;02384 -1;03258 -1;03504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00439 P001.0571;01229 P001.0531;01652 P001.0524;02177 P001.0532;02384 P001.0526;02692 P001.057\
    3;02996 P001.0528;03258 P001.0534;03504 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (533707) 16777216, degreeTerms% "00436 1;00439 -\
    1;01229 -1;01652 -1;02692 -1;02996 -1;02177 -1;02384 -1;03258 -1;03504 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01892 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1999563) 33554432, degreeTerms% "01892 1;0\
    1895 -1;04781 -1;06104 -1;07148 -2;08710 -2;11963 -1;12060 -1;07274 -1;12388 -1;09931 -2;1\
    2695 -2;13126 -1;13341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01895 P002.0921;04781 P002.0938;06104 P002.0923;07148 P002.0939;08710 P002.0925;07148 P002.094\
    0;08710 P002.0927;11963 P002.0941;12060 P002.0929;07274 P002.0942;12388 P002.0931;09931 P002.0\
    943;12695 P002.0933;09931 P002.0944;12695 P002.0935;13126 P002.0945;13341 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01892 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-861651) 33554432, degreeTerms% "01892 1;01899 \
    -1;04512 -1;06104 -1;06239 -2;08710 -2;09108 -1;12060 -1;12326 -1;12388 -1;12565 -2;12695 -2;1\
    2982 -1;13341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01899 P002.0921;04512 P002.0922;06104 P002.0923;06239 P002.0924;08710 P002.0925;06239 P002.092\
    6;08710 P002.0927;09108 P002.0928;12060 P002.0929;12326 P002.0955;12388 P002.0931;12565 P002.0\
    932;12695 P002.0933;12565 P002.0934;12695 P002.0935;12982 P002.0936;13341 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01892 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-32447) 2097152, degreeTerms% "01892 1;0189\
    4 -1;05126 -1;07148 -1;06239 -1;08710 -1;08553 -1;11963 -1;09108 -1;12060 -1;09559 -1;0993\
    1 -1;12565 -1;12695 -1;12817 -1;13126 -1;12982 -1;13341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01894 P002.0946;05126 P002.0947;06239 P002.0924;07148 P002.0939;08710 P002.0925;08553 P002.094\
    8;09108 P002.0928;11963 P002.0941;12060 P002.0929;09559 P002.0949;12565 P002.0932;09931 P002.0\
    943;12695 P002.0933;12817 P002.0950;12982 P002.0936;13126 P002.0945;13341 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-32447) 2097152, degreeTerms% "01892 1;0189\
    4 -1;05126 -1;07148 -1;06239 -1;08710 -1;08553 -1;11963 -1;09108 -1;12060 -1;09559 -1;0993\
    1 -1;12565 -1;12695 -1;12817 -1;13126 -1;12982 -1;13341 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04080
end
end
