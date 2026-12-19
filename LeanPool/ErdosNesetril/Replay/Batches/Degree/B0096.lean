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
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P001
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R003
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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00511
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
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P002
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P003
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005

public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P037

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0096 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06144


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05733 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1137661) 67108864, degreeTerms% "05733 1;05739 -\
    1;16383 -1;17204 -1;17210 -1;18801 -1;18351 -1;19300 -1;22442 -1;23126 -1;18357 -1;22449 -1;19\
    314 -1;23134 -1;25732 -1;26393 -1;26402 -1;27258 -1;24606 -1;25023 -1;25031 -1;27381 -1;27700 \
    -1;28042 -1;28863 -1;29593 -1;27708 -1;28872 -1;28051 -1;29603 -1;29876 -1;30169 -1;30179 -1;3\
    0284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05739 P000.0049;16383 P001.0367;17204 P001.0368;17210 P001.0369;18801 P001.0370;18351 P001.037\
    1;19300 P001.0372;22442 P001.0373;23126 P001.0374;18357 P001.0375;22449 P001.0376;19314 P001.0\
    377;23134 P001.0378;25732 P001.0379;26393 P001.0380;26402 P001.0381;27258 P001.0382;24606 P001\
    .0383;25023 P001.0384;25031 P001.0385;27381 P001.0386;27700 P001.0387;28042 P001.0388;28863 P0\
    01.0389;29593 P001.0390;27708 P001.0391;28872 P001.0392;28051 P001.0393;29603 P001.0394;29876 \
    P001.0395;30169 P001.0396;30179 P001.0397;30284 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05733 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-5843) 16777216, degreeTerms% "05733 1;0573\
    8 -1;16977 -1;17204 -1;18687 -1;18801 -1;19151 -1;19300 -1;23019 -1;23126 -1;22286 -1;2244\
    9 -1;23027 -1;23134 -1;26326 -1;26393 -1;27207 -1;27258 -1;24939 -1;25023 -1;27345 -1;2738\
    1 -1;27975 -1;28042 -1;29502 -1;29593 -1;28794 -1;28872 -1;29512 -1;29603 -1;30078 -1;3016\
    9 -1;30248 -1;30284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05738 P000.0049;16977 P001.0399;17204 P001.0368;18687 P001.0400;18801 P001.0370;19151 P001.040\
    1;19300 P001.0372;23019 P001.0402;23126 P001.0374;22286 P001.0403;22449 P001.0376;23027 P001.0\
    404;23134 P001.0378;26326 P001.0405;26393 P001.0380;27207 P001.0406;27258 P001.0382;24939 P001\
    .0407;25023 P001.0384;27345 P001.0408;27381 P001.0386;27975 P001.0409;28042 P001.0388;29502 P0\
    01.0410;29593 P001.0390;28794 P001.0411;28872 P001.0392;29512 P001.0412;29603 P001.0394;30078 \
    P001.0413;30169 P001.0396;30248 P001.0414;30284 P001.0398"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05733 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (405225) 67108864, degreeTerms% "05733 1;0573\
    7 -1;16983 -1;17210 -1;18687 -1;18801 -1;22278 -1;22442 -1;23019 -1;23126 -1;19167 -1;1931\
    4 -1;23027 -1;23134 -1;26342 -1;26402 -1;27207 -1;27258 -1;24947 -1;25031 -1;27345 -1;2738\
    1 -1;28785 -1;28863 -1;29502 -1;29593 -1;27991 -1;28051 -1;29512 -1;29603 -1;30088 -1;3017\
    9 -1;30248 -1;30284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05737 P000.0049;16983 P001.0415;17210 P001.0369;18687 P001.0400;18801 P001.0370;22278 P001.041\
    6;22442 P001.0373;23019 P001.0402;23126 P001.0374;19167 P001.0417;19314 P001.0377;23027 P001.0\
    404;23134 P001.0378;26342 P001.0418;26402 P001.0381;27207 P001.0406;27258 P001.0382;24947 P001\
    .0419;25031 P001.0385;27345 P001.0408;27381 P001.0386;28785 P001.0420;28863 P001.0389;29502 P0\
    01.0410;29593 P001.0390;27991 P001.0421;28051 P001.0393;29512 P001.0412;29603 P001.0394;30088 \
    P001.0422;30179 P001.0397;30248 P001.0414;30284 P001.0398"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05733 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (52957) 16777216, degreeTerms% "05733 1;0573\
    6 -1;18168 -1;18351 -1;19151 -1;19300 -1;22278 -1;22442 -1;23019 -1;23126 -1;25708 -1;2573\
    2 -1;26326 -1;26393 -1;26342 -1;26402 -1;27207 -1;27258 -1;27644 -1;27700 -1;27975 -1;2804\
    2 -1;28785 -1;28863 -1;29502 -1;29593 -1;29830 -1;29876 -1;30078 -1;30169 -1;30088 -1;3017\
    9 -1;30248 -1;30284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05736 P000.0049;18168 P001.0423;18351 P001.0371;19151 P001.0401;19300 P001.0372;22278 P001.041\
    6;22442 P001.0373;23019 P001.0402;23126 P001.0374;25708 P001.0424;25732 P001.0379;26326 P001.0\
    405;26393 P001.0380;26342 P001.0418;26402 P001.0381;27207 P001.0406;27258 P001.0382;27644 P001\
    .0425;27700 P001.0387;27975 P001.0409;28042 P001.0388;28785 P001.0420;28863 P001.0389;29502 P0\
    01.0410;29593 P001.0390;29830 P001.0426;29876 P001.0395;30078 P001.0413;30169 P001.0396;30088 \
    P001.0422;30179 P001.0397;30248 P001.0414;30284 P001.0398"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05733 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (46531) 16777216, degreeTerms% "05733 1;0573\
    5 -1;18178 -1;18357 -1;22286 -1;22449 -1;19167 -1;19314 -1;23027 -1;23134 -1;25708 -1;2573\
    2 -1;26326 -1;26393 -1;26342 -1;26402 -1;27207 -1;27258 -1;27658 -1;27708 -1;28794 -1;2887\
    2 -1;27991 -1;28051 -1;29512 -1;29603 -1;29830 -1;29876 -1;30078 -1;30169 -1;30088 -1;3017\
    9 -1;30248 -1;30284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05735 P000.0049;18178 P001.0427;18357 P001.0375;22286 P001.0403;22449 P001.0376;19167 P001.041\
    7;19314 P001.0377;23027 P001.0404;23134 P001.0378;25708 P001.0424;25732 P001.0379;26326 P001.0\
    405;26393 P001.0380;26342 P001.0418;26402 P001.0381;27207 P001.0406;27258 P001.0382;27658 P001\
    .0428;27708 P001.0391;28794 P001.0411;28872 P001.0392;27991 P001.0421;28051 P001.0393;29512 P0\
    01.0412;29603 P001.0394;29830 P001.0426;29876 P001.0395;30078 P001.0413;30169 P001.0396;30088 \
    P001.0422;30179 P001.0397;30248 P001.0414;30284 P001.0398"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05733 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-532859) 67108864, degreeTerms% "05733 1;05734 -\
    1;24523 -1;24606 -1;24939 -1;25023 -1;24947 -1;25031 -1;27345 -1;27381 -1;27644 -1;27700 -1;27\
    975 -1;28042 -1;28785 -1;28863 -1;29502 -1;29593 -1;27658 -1;27708 -1;28794 -1;28872 -1;27991 \
    -1;28051 -1;29512 -1;29603 -1;29830 -1;29876 -1;30078 -1;30169 -1;30088 -1;30179 -1;30248 -1;3\
    0284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05734 P000.0049;24523 P001.0429;24606 P001.0383;24939 P001.0407;25023 P001.0384;24947 P001.041\
    9;25031 P001.0385;27345 P001.0408;27381 P001.0386;27644 P001.0425;27700 P001.0387;27975 P001.0\
    409;28042 P001.0388;28785 P001.0420;28863 P001.0389;29502 P001.0410;29593 P001.0390;27658 P001\
    .0428;27708 P001.0391;28794 P001.0411;28872 P001.0392;27991 P001.0421;28051 P001.0393;29512 P0\
    01.0412;29603 P001.0394;29830 P001.0426;29876 P001.0395;30078 P001.0413;30169 P001.0396;30088 \
    P001.0422;30179 P001.0397;30248 P001.0414;30284 P001.0398"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02939 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1033407) 67108864, degreeTerms% "02939 1;02944 \
    -1;05746 -1;07954 -1;07987 -1;10831 -1;10057 -1;11306 -1;13239 -1;14176 -1;10144 -1;13293 -1;1\
    1400 -1;14214 -1;14604 -1;14961 -1;15020 -1;15365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02944 P000.0048;05746 P000.0049;07954 P000.0050;07987 P000.0051;10831 P000.0052;10057 P000.009\
    1;11306 P000.0054;13239 P000.0055;14176 P000.0056;10144 P000.0083;13293 P000.0058;11400 P000.0\
    059;14214 P000.0060;14604 P000.0092;14961 P000.0062;15020 P000.0082;15365 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02939 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1620019) 67108864, degreeTerms% "02939 1;02943 \
    -1;06618 -1;07954 -1;10253 -1;10831 -1;10626 -1;11306 -1;13728 -1;14176 -1;12716 -1;13293 -1;1\
    3775 -1;14214 -1;14726 -1;14961 -1;15203 -1;15365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02943 P000.0048;06618 P000.0065;07954 P000.0050;10253 P000.0066;10831 P000.0052;10626 P000.006\
    7;11306 P000.0054;13728 P000.0068;14176 P000.0056;12716 P000.0069;13293 P000.0058;13775 P000.0\
    070;14214 P000.0060;14726 P000.0071;14961 P000.0062;15203 P000.0072;15365 P000.0064"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02939 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-709687) 67108864, degreeTerms% "02939 1;02942 -\
    1;06639 -1;07987 -1;10253 -1;10831 -1;12677 -1;13239 -1;13728 -1;14176 -1;10689 -1;11400 -1;13\
    775 -1;14214 -1;14832 -1;15020 -1;15203 -1;15365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02942 P000.0048;06639 P000.0073;07987 P000.0051;10253 P000.0066;10831 P000.0052;12677 P000.007\
    4;13239 P000.0055;13728 P000.0068;14176 P000.0056;10689 P000.0075;11400 P000.0059;13775 P000.0\
    070;14214 P000.0060;14832 P000.0076;15020 P000.0082;15203 P000.0072;15365 P000.0064"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02939 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1330113) 67108864, degreeTerms% "02939 1;02941 \
    -1;08661 -1;10057 -1;10626 -1;11306 -1;12677 -1;13239 -1;13728 -1;14176 -1;13462 -1;14604 -1;1\
    4726 -1;14961 -1;14832 -1;15020 -1;15203 -1;15365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02941 P000.0048;08661 P000.0077;10057 P000.0091;10626 P000.0067;11306 P000.0054;12677 P000.007\
    4;13239 P000.0055;13728 P000.0068;14176 P000.0056;13462 P000.0078;14604 P000.0092;14726 P000.0\
    071;14961 P000.0062;14832 P000.0076;15020 P000.0082;15203 P000.0072;15365 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02939 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-422243) 33554432, degreeTerms% "02939 1;02940 \
    -1;08871 -1;10144 -1;12716 -1;13293 -1;10689 -1;11400 -1;13775 -1;14214 -1;13462 -1;14604 -1;1\
    4726 -1;14961 -1;14832 -1;15020 -1;15203 -1;15365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02940 P000.0048;08871 P000.0079;10144 P000.0083;12716 P000.0069;13293 P000.0058;10689 P000.007\
    5;11400 P000.0059;13775 P000.0070;14214 P000.0060;13462 P000.0078;14604 P000.0092;14726 P000.0\
    071;14961 P000.0062;14832 P000.0076;15020 P000.0082;15203 P000.0072;15365 P000.0064"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05740 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (517595) 16777216, degreeTerms% "05740 1;05746 -\
    1;16384 -1;17212 -1;17218 -1;18808 -1;18343 -1;19301 -1;22452 -1;23138 -1;18358 -1;22461 -1;19\
    317 -1;23145 -1;25726 -1;26394 -1;26404 -1;27259 -1;24614 -1;25034 -1;25042 -1;27382 -1;27701 \
    -1;28043 -1;28874 -1;29605 -1;27710 -1;28883 -1;28053 -1;29615 -1;29877 -1;30181 -1;30191 -1;3\
    0285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05746 P000.0049;16384 P001.0367;17212 P001.0368;17218 P001.0369;18808 P001.0370;18343 R003.112\
    0;19301 P001.0372;22452 P001.0373;23138 P001.0374;18358 P001.0435;22461 P001.0376;19317 P001.0\
    377;23145 P001.0378;25726 R003.1121;26394 P001.0380;26404 P001.0431;27259 P001.0382;24614 P001\
    .0383;25034 P001.0437;25042 P001.0385;27382 P001.0438;27701 P001.0387;28043 P001.0388;28874 P0\
    01.0389;29605 P001.0390;27710 P001.0391;28883 P001.0392;28053 P001.0393;29615 P001.0394;29877 \
    P001.0395;30181 P001.0396;30191 P001.0397;30285 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05740 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-138783) 33554432, degreeTerms% "05740 1;05\
    745 -1;16986 -1;17212 -1;18688 -1;18808 -1;19153 -1;19301 -1;23031 -1;23138 -1;22298 -1;22\
    461 -1;23040 -1;23145 -1;26327 -1;26394 -1;27208 -1;27259 -1;24958 -1;25034 -1;27353 -1;27\
    382 -1;27976 -1;28043 -1;29514 -1;29605 -1;28805 -1;28883 -1;29524 -1;29615 -1;30090 -1;30\
    181 -1;30249 -1;30285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05745 P000.0049;16986 P001.0399;17212 P001.0368;18688 P001.0400;18808 P001.0370;19153 P001.040\
    1;19301 P001.0372;23031 P001.0402;23138 P001.0374;22298 P001.0403;22461 P001.0376;23040 P001.0\
    404;23145 P001.0378;26327 P001.0405;26394 P001.0380;27208 P001.0406;27259 P001.0382;24958 P001\
    .0407;25034 P001.0437;27353 P001.0408;27382 P001.0438;27976 P001.0409;28043 P001.0388;29514 P0\
    01.0410;29605 P001.0390;28805 P001.0411;28883 P001.0392;29524 P001.0412;29615 P001.0394;30090 \
    P001.0413;30181 P001.0396;30249 P001.0414;30285 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05740 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1232587) 67108864, degreeTerms% "05740 1;05\
    744 -1;16993 -1;17218 -1;18688 -1;18808 -1;22290 -1;22452 -1;23031 -1;23138 -1;19170 -1;19\
    317 -1;23040 -1;23145 -1;26346 -1;26404 -1;27208 -1;27259 -1;24965 -1;25042 -1;27353 -1;27\
    382 -1;28796 -1;28874 -1;29514 -1;29605 -1;28003 -1;28053 -1;29524 -1;29615 -1;30100 -1;30\
    191 -1;30249 -1;30285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05744 P000.0049;16993 P001.0415;17218 P001.0369;18688 P001.0400;18808 P001.0370;22290 P001.041\
    6;22452 P001.0373;23031 P001.0402;23138 P001.0374;19170 P001.0417;19317 P001.0377;23040 P001.0\
    404;23145 P001.0378;26346 P001.0418;26404 P001.0431;27208 P001.0406;27259 P001.0382;24965 P001\
    .0419;25042 P001.0385;27353 P001.0408;27382 P001.0438;28796 P001.0420;28874 P001.0389;29514 P0\
    01.0410;29605 P001.0390;28003 P001.0421;28053 P001.0393;29524 P001.0412;29615 P001.0394;30100 \
    P001.0422;30191 P001.0397;30249 P001.0414;30285 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05740 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-211863) 67108864, degreeTerms% "05740 1;05\
    743 -1;18155 -1;18343 -1;19153 -1;19301 -1;22290 -1;22452 -1;23031 -1;23138 -1;25695 -1;25\
    726 -1;26327 -1;26394 -1;26346 -1;26404 -1;27208 -1;27259 -1;27645 -1;27701 -1;27976 -1;28\
    043 -1;28796 -1;28874 -1;29514 -1;29605 -1;29831 -1;29877 -1;30090 -1;30181 -1;30100 -1;30\
    191 -1;30249 -1;30285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05743 P000.0049;18155 P001.0423;18343 R003.1120;19153 P001.0401;19301 P001.0372;22290 P001.041\
    6;22452 P001.0373;23031 P001.0402;23138 P001.0374;25695 P001.0424;25726 R003.1121;26327 P001.0\
    405;26394 P001.0380;26346 P001.0418;26404 P001.0431;27208 P001.0406;27259 P001.0382;27645 P001\
    .0425;27701 P001.0387;27976 P001.0409;28043 P001.0388;28796 P001.0420;28874 P001.0389;29514 P0\
    01.0410;29605 P001.0390;29831 P001.0426;29877 P001.0395;30090 P001.0413;30181 P001.0396;30100 \
    P001.0422;30191 P001.0397;30249 P001.0414;30285 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05740 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-313701) 33554432, degreeTerms% "05740 1;05\
    742 -1;18179 -1;18358 -1;22298 -1;22461 -1;19170 -1;19317 -1;23040 -1;23145 -1;25695 -1;25\
    726 -1;26327 -1;26394 -1;26346 -1;26404 -1;27208 -1;27259 -1;27669 -1;27710 -1;28805 -1;28\
    883 -1;28003 -1;28053 -1;29524 -1;29615 -1;29831 -1;29877 -1;30090 -1;30181 -1;30100 -1;30\
    191 -1;30249 -1;30285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05742 P000.0049;18179 P001.0427;18358 P001.0435;22298 P001.0403;22461 P001.0376;19170 P001.041\
    7;19317 P001.0377;23040 P001.0404;23145 P001.0378;25695 P001.0424;25726 R003.1121;26327 P001.0\
    405;26394 P001.0380;26346 P001.0418;26404 P001.0431;27208 P001.0406;27259 P001.0382;27669 P001\
    .0428;27710 P001.0391;28805 P001.0411;28883 P001.0392;28003 P001.0421;28053 P001.0393;29524 P0\
    01.0412;29615 P001.0394;29831 P001.0426;29877 P001.0395;30090 P001.0413;30181 P001.0396;30100 \
    P001.0422;30191 P001.0397;30249 P001.0414;30285 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06160


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05740 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1430753) 67108864, degreeTerms% "05740 1;05741 -\
    1;24530 -1;24614 -1;24958 -1;25034 -1;24965 -1;25042 -1;27353 -1;27382 -1;27645 -1;27701 -1;27\
    976 -1;28043 -1;28796 -1;28874 -1;29514 -1;29605 -1;27669 -1;27710 -1;28805 -1;28883 -1;28003 \
    -1;28053 -1;29524 -1;29615 -1;29831 -1;29877 -1;30090 -1;30181 -1;30100 -1;30191 -1;30249 -1;3\
    0285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05741 P000.0049;24530 P001.0429;24614 P001.0383;24958 P001.0407;25034 P001.0437;24965 P001.041\
    9;25042 P001.0385;27353 P001.0408;27382 P001.0438;27645 P001.0425;27701 P001.0387;27976 P001.0\
    409;28043 P001.0388;28796 P001.0420;28874 P001.0389;29514 P001.0410;29605 P001.0390;27669 P001\
    .0428;27710 P001.0391;28805 P001.0411;28883 P001.0392;28003 P001.0421;28053 P001.0393;29524 P0\
    01.0412;29615 P001.0394;29831 P001.0426;29877 P001.0395;30090 P001.0413;30181 P001.0396;30100 \
    P001.0422;30191 P001.0397;30249 P001.0414;30285 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02954 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1934423) 67108864, degreeTerms% "02954 1;02957 \
    -1;05751 -1;07961 -2;10836 -1;10076 -2;11319 -2;13252 -2;14182 -2;14609 -1;14973 -2;15370 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02957 P000.0080;05751 P000.0049;07961 P000.0050;07961 P000.0051;10836 P000.0052;10076 P000.009\
    1;11319 P000.0054;13252 P000.0055;14182 P000.0056;10076 P000.0083;13252 P000.0058;11319 P000.0\
    059;14182 P000.0060;14609 P000.0092;14973 P000.0062;14973 P000.0082;15370 P000.0064"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02954 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-50289) 16777216, degreeTerms% "02954 1;0295\
    6 -1;06625 -1;07961 -1;10258 -1;10836 -1;10640 -1;11319 -1;13735 -2;14182 -2;12684 -1;1325\
    2 -1;14740 -1;14973 -1;15208 -1;15370 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02956 P000.0080;06625 P000.0065;07961 P000.0050;10258 P000.0066;10836 P000.0052;10640 P000.006\
    7;11319 P000.0054;13735 P000.0068;14182 P000.0056;12684 P000.0069;13252 P000.0058;13735 P000.0\
    070;14182 P000.0060;14740 P000.0071;14973 P000.0062;15208 P000.0072;15370 P000.0064"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02954 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-50289) 16777216, degreeTerms% "02954 1;0295\
    6 -1;06625 -1;07961 -1;10258 -1;10836 -1;12684 -1;13252 -1;13735 -2;14182 -2;10640 -1;1131\
    9 -1;14740 -1;14973 -1;15208 -1;15370 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02956 P000.0080;06625 P000.0065;07961 P000.0050;10258 P000.0066;10836 P000.0052;10640 P000.006\
    7;11319 P000.0054;13735 P000.0068;14182 P000.0056;12684 P000.0069;13252 P000.0058;13735 P000.0\
    070;14182 P000.0060;14740 P000.0071;14973 P000.0062;15208 P000.0072;15370 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02954 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (186695) 33554432, degreeTerms% "02954 1;0295\
    5 -1;08696 -1;10076 -1;10640 -1;11319 -1;12684 -1;13252 -1;13735 -1;14182 -1;13482 -1;1460\
    9 -1;14740 -2;14973 -2;15208 -1;15370 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02955 P000.0080;08696 P000.0077;10076 P000.0091;10640 P000.0067;11319 P000.0054;12684 P000.007\
    4;13252 P000.0055;13735 P000.0068;14182 P000.0056;13482 P000.0078;14609 P000.0092;14740 P000.0\
    071;14973 P000.0062;14740 P000.0076;14973 P000.0082;15208 P000.0072;15370 P000.0064"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02954 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (186695) 33554432, degreeTerms% "02954 1;0295\
    5 -1;08696 -1;10076 -1;12684 -1;13252 -1;10640 -1;11319 -1;13735 -1;14182 -1;13482 -1;1460\
    9 -1;14740 -2;14973 -2;15208 -1;15370 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02955 P000.0080;08696 P000.0077;10076 P000.0091;10640 P000.0067;11319 P000.0054;12684 P000.007\
    4;13252 P000.0055;13735 P000.0068;14182 P000.0056;13482 P000.0078;14609 P000.0092;14740 P000.0\
    071;14973 P000.0062;14740 P000.0076;14973 P000.0082;15208 P000.0072;15370 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05747 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-571351) 33554432, degreeTerms% "05747 1;05751 -\
    1;16385 -1;17213 -2;18809 -1;18346 -2;19303 -2;22454 -2;23139 -2;25727 -1;26396 -2;27260 -1;24\
    615 -1;25036 -2;27383 -1;27704 -2;28046 -2;28875 -2;29606 -2;29878 -1;30182 -2;30286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05751 P000.0049;16385 P001.0367;17213 P001.0368;17213 P001.0369;18809 P001.0370;18346 R003.112\
    0;19303 P001.0372;22454 P001.0373;23139 P001.0374;18346 P001.0435;22454 P001.0376;19303 P001.0\
    377;23139 P001.0378;25727 R003.1121;26396 P001.0380;26396 P001.0431;27260 P001.0382;24615 P001\
    .0383;25036 P001.0437;25036 R003.1122;27383 R003.1123;27704 P001.0387;28046 P001.0388;28875 P0\
    01.0389;29606 P001.0390;27704 P001.0432;28875 P001.0392;28046 P001.0433;29606 P001.0394;29878 \
    P001.0395;30182 P001.0396;30182 P001.0397;30286 P001.0398"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05747 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (699475) 67108864, degreeTerms% "05747 1;0575\
    0 -1;16987 -1;17213 -1;18689 -1;18809 -1;19155 -1;19303 -1;23032 -2;23139 -2;22291 -1;2245\
    4 -1;26329 -1;26396 -1;27209 -1;27260 -1;24959 -1;25036 -1;27354 -1;27383 -1;27979 -1;2804\
    6 -1;29515 -2;29606 -2;28797 -1;28875 -1;30091 -1;30182 -1;30250 -1;30286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05750 P001.0434;16987 P001.0399;17213 P001.0368;18689 P001.0400;18809 P001.0370;19155 P001.040\
    1;19303 P001.0372;23032 P001.0402;23139 P001.0374;22291 P001.0403;22454 P001.0376;23032 P001.0\
    404;23139 P001.0378;26329 P001.0405;26396 P001.0380;27209 P001.0406;27260 P001.0382;24959 P001\
    .0407;25036 P001.0437;27354 P001.0408;27383 R003.1123;27979 P001.0409;28046 P001.0388;29515 P0\
    01.0410;29606 P001.0390;28797 P001.0411;28875 P001.0392;29515 P001.0412;29606 P001.0394;30091 \
    P001.0413;30182 P001.0396;30250 P001.0414;30286 P001.0398"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05747 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (699475) 67108864, degreeTerms% "05747 1;0575\
    0 -1;16987 -1;17213 -1;18689 -1;18809 -1;22291 -1;22454 -1;23032 -2;23139 -2;19155 -1;1930\
    3 -1;26329 -1;26396 -1;27209 -1;27260 -1;24959 -1;25036 -1;27354 -1;27383 -1;28797 -1;2887\
    5 -1;29515 -2;29606 -2;27979 -1;28046 -1;30091 -1;30182 -1;30250 -1;30286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05750 P001.0434;16987 P001.0399;17213 P001.0368;18689 P001.0400;18809 P001.0370;19155 P001.040\
    1;19303 P001.0372;23032 P001.0402;23139 P001.0374;22291 P001.0403;22454 P001.0376;23032 P001.0\
    404;23139 P001.0378;26329 P001.0405;26396 P001.0380;27209 P001.0406;27260 P001.0382;24959 P001\
    .0407;25036 P001.0437;27354 P001.0408;27383 R003.1123;27979 P001.0409;28046 P001.0388;29515 P0\
    01.0410;29606 P001.0390;28797 P001.0411;28875 P001.0392;29515 P001.0412;29606 P001.0394;30091 \
    P001.0413;30182 P001.0396;30250 P001.0414;30286 P001.0398"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05747 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (674559) 67108864, degreeTerms% "05747 1;0574\
    9 -1;18158 -1;18346 -1;19155 -1;19303 -1;22291 -1;22454 -1;23032 -1;23139 -1;25696 -1;2572\
    7 -1;26329 -2;26396 -2;27209 -1;27260 -1;27648 -1;27704 -1;27979 -1;28046 -1;28797 -1;2887\
    5 -1;29515 -1;29606 -1;29832 -1;29878 -1;30091 -2;30182 -2;30250 -1;30286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05749 P001.0434;18158 P001.0423;18346 R003.1120;19155 P001.0401;19303 P001.0372;22291 P001.041\
    6;22454 P001.0373;23032 P001.0402;23139 P001.0374;25696 P001.0424;25727 R003.1121;26329 P001.0\
    405;26396 P001.0380;26329 P001.0418;26396 P001.0431;27209 P001.0406;27260 P001.0382;27648 P001\
    .0425;27704 P001.0387;27979 P001.0409;28046 P001.0388;28797 P001.0420;28875 P001.0389;29515 P0\
    01.0410;29606 P001.0390;29832 P001.0426;29878 P001.0395;30091 P001.0413;30182 P001.0396;30091 \
    P001.0422;30182 P001.0397;30250 P001.0414;30286 P001.0398"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05747 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (674559) 67108864, degreeTerms% "05747 1;05749 -\
    1;18158 -1;18346 -1;22291 -1;22454 -1;19155 -1;19303 -1;23032 -1;23139 -1;25696 -1;25727 -1;26\
    329 -2;26396 -2;27209 -1;27260 -1;27648 -1;27704 -1;28797 -1;28875 -1;27979 -1;28046 -1;29515 \
    -1;29606 -1;29832 -1;29878 -1;30091 -2;30182 -2;30250 -1;30286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05749 P001.0434;18158 P001.0423;18346 R003.1120;19155 P001.0401;19303 P001.0372;22291 P001.041\
    6;22454 P001.0373;23032 P001.0402;23139 P001.0374;25696 P001.0424;25727 R003.1121;26329 P001.0\
    405;26396 P001.0380;26329 P001.0418;26396 P001.0431;27209 P001.0406;27260 P001.0382;27648 P001\
    .0425;27704 P001.0387;27979 P001.0409;28046 P001.0388;28797 P001.0420;28875 P001.0389;29515 P0\
    01.0410;29606 P001.0390;29832 P001.0426;29878 P001.0395;30091 P001.0413;30182 P001.0396;30091 \
    P001.0422;30182 P001.0397;30250 P001.0414;30286 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05747 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (148625) 33554432, degreeTerms% "05747 1;05748 -\
    1;24531 -1;24615 -1;24959 -2;25036 -2;27354 -1;27383 -1;27648 -2;27704 -2;27979 -2;28046 -2;28\
    797 -2;28875 -2;29515 -2;29606 -2;29832 -1;29878 -1;30091 -2;30182 -2;30250 -1;30286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05748 P000.0049;24531 P001.0429;24615 P001.0383;24959 P001.0407;25036 P001.0437;24959 P001.041\
    9;25036 R003.1122;27354 P001.0408;27383 R003.1123;27648 P001.0425;27704 P001.0387;27979 P001.0\
    409;28046 P001.0388;28797 P001.0420;28875 P001.0389;29515 P001.0410;29606 P001.0390;27648 P001\
    .0428;27704 P001.0432;28797 P001.0411;28875 P001.0392;27979 P001.0421;28046 P001.0433;29515 P0\
    01.0412;29606 P001.0394;29832 P001.0426;29878 P001.0395;30091 P001.0413;30182 P001.0396;30091 \
    P001.0422;30182 P001.0397;30250 P001.0414;30286 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05752 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-46473) 33554432, degreeTerms% "05752 1;05758 -\
    1;16386 -1;17214 -1;17220 -1;18810 -1;18348 -1;19304 -1;22455 -1;23140 -1;18360 -1;22462 -1;19\
    318 -1;23146 -1;25729 -1;26397 -1;26405 -1;27261 -1;24610 -1;25035 -1;25036 -1;27383 -1;27703 \
    -1;28045 -1;28876 -1;29607 -1;27711 -1;28884 -1;28054 -1;29616 -1;29879 -1;30183 -1;30192 -1;3\
    0287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05758 P000.0049;16386 P001.0367;17214 P001.0368;17220 P001.0369;18810 P001.0370;18348 R003.112\
    0;19304 P001.0372;22455 P001.0373;23140 P001.0374;18360 P001.0435;22462 P001.0376;19318 P001.0\
    377;23146 P001.0378;25729 R003.1121;26397 P001.0380;26405 P001.0431;27261 P001.0382;24610 P001\
    .0383;25035 P001.0384;25036 P001.0385;27383 P001.0386;27703 P001.0387;28045 P001.0388;28876 P0\
    01.0389;29607 P001.0390;27711 P001.0432;28884 P001.0392;28054 P001.0433;29616 P001.0394;29879 \
    P001.0395;30183 P001.0396;30192 P001.0397;30287 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05752 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-159155) 67108864, degreeTerms% "05752 1;05\
    757 -1;16988 -1;17214 -1;18690 -1;18810 -1;19156 -1;19304 -1;23033 -1;23140 -1;22299 -1;22\
    462 -1;23041 -1;23146 -1;26330 -1;26397 -1;27210 -1;27261 -1;24951 -1;25035 -1;27348 -1;27\
    383 -1;27978 -1;28045 -1;29516 -1;29607 -1;28806 -1;28884 -1;29525 -1;29616 -1;30092 -1;30\
    183 -1;30251 -1;30287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05757 P000.0049;16988 P001.0399;17214 P001.0368;18690 P001.0400;18810 P001.0370;19156 P001.040\
    1;19304 P001.0372;23033 P001.0402;23140 P001.0374;22299 P001.0403;22462 P001.0376;23041 P001.0\
    404;23146 P001.0378;26330 P001.0405;26397 P001.0380;27210 P001.0406;27261 P001.0382;24951 P001\
    .0407;25035 P001.0384;27348 P001.0408;27383 P001.0386;27978 P001.0409;28045 P001.0388;29516 P0\
    01.0410;29607 P001.0390;28806 P001.0411;28884 P001.0392;29525 P001.0412;29616 P001.0394;30092 \
    P001.0413;30183 P001.0396;30251 P001.0414;30287 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05752 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-690693) 33554432, degreeTerms% "05752 1;05\
    756 -1;16994 -1;17220 -1;18690 -1;18810 -1;22292 -1;22455 -1;23033 -1;23140 -1;19171 -1;19\
    318 -1;23041 -1;23146 -1;26347 -1;26405 -1;27210 -1;27261 -1;24952 -1;25036 -1;27348 -1;27\
    383 -1;28798 -1;28876 -1;29516 -1;29607 -1;27996 -1;28054 -1;29525 -1;29616 -1;30101 -1;30\
    192 -1;30251 -1;30287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05756 P000.0049;16994 P001.0415;17220 P001.0369;18690 P001.0400;18810 P001.0370;22292 P001.041\
    6;22455 P001.0373;23033 P001.0402;23140 P001.0374;19171 P001.0417;19318 P001.0377;23041 P001.0\
    404;23146 P001.0378;26347 P001.0418;26405 P001.0431;27210 P001.0406;27261 P001.0382;24952 P001\
    .0419;25036 P001.0385;27348 P001.0408;27383 P001.0386;28798 P001.0420;28876 P001.0389;29516 P0\
    01.0410;29607 P001.0390;27996 P001.0421;28054 P001.0433;29525 P001.0412;29616 P001.0394;30101 \
    P001.0422;30192 P001.0397;30251 P001.0414;30287 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05752 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-931659) 67108864, degreeTerms% "05752 1;05\
    755 -1;18159 -1;18348 -1;19156 -1;19304 -1;22292 -1;22455 -1;23033 -1;23140 -1;25699 -1;25\
    729 -1;26330 -1;26397 -1;26347 -1;26405 -1;27210 -1;27261 -1;27647 -1;27703 -1;27978 -1;28\
    045 -1;28798 -1;28876 -1;29516 -1;29607 -1;29833 -1;29879 -1;30092 -1;30183 -1;30101 -1;30\
    192 -1;30251 -1;30287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05755 P000.0049;18159 P001.0423;18348 R003.1120;19156 P001.0401;19304 P001.0372;22292 P001.041\
    6;22455 P001.0373;23033 P001.0402;23140 P001.0374;25699 P001.0424;25729 R003.1121;26330 P001.0\
    405;26397 P001.0380;26347 P001.0418;26405 P001.0431;27210 P001.0406;27261 P001.0382;27647 P001\
    .0425;27703 P001.0387;27978 P001.0409;28045 P001.0388;28798 P001.0420;28876 P001.0389;29516 P0\
    01.0410;29607 P001.0390;29833 P001.0426;29879 P001.0395;30092 P001.0413;30183 P001.0396;30101 \
    P001.0422;30192 P001.0397;30251 P001.0414;30287 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06176


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05752 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1600621) 67108864, degreeTerms% "05752 1;05\
    754 -1;18180 -1;18360 -1;22299 -1;22462 -1;19171 -1;19318 -1;23041 -1;23146 -1;25699 -1;25\
    729 -1;26330 -1;26397 -1;26347 -1;26405 -1;27210 -1;27261 -1;27663 -1;27711 -1;28806 -1;28\
    884 -1;27996 -1;28054 -1;29525 -1;29616 -1;29833 -1;29879 -1;30092 -1;30183 -1;30101 -1;30\
    192 -1;30251 -1;30287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05754 P000.0049;18180 P001.0427;18360 P001.0435;22299 P001.0403;22462 P001.0376;19171 P001.041\
    7;19318 P001.0377;23041 P001.0404;23146 P001.0378;25699 P001.0424;25729 R003.1121;26330 P001.0\
    405;26397 P001.0380;26347 P001.0418;26405 P001.0431;27210 P001.0406;27261 P001.0382;27663 P001\
    .0428;27711 P001.0432;28806 P001.0411;28884 P001.0392;27996 P001.0421;28054 P001.0433;29525 P0\
    01.0412;29616 P001.0394;29833 P001.0426;29879 P001.0395;30092 P001.0413;30183 P001.0396;30101 \
    P001.0422;30192 P001.0397;30251 P001.0414;30287 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05752 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (483151) 33554432, degreeTerms% "05752 1;0575\
    3 -1;24526 -1;24610 -1;24951 -1;25035 -1;24952 -1;25036 -1;27348 -1;27383 -1;27647 -1;2770\
    3 -1;27978 -1;28045 -1;28798 -1;28876 -1;29516 -1;29607 -1;27663 -1;27711 -1;28806 -1;2888\
    4 -1;27996 -1;28054 -1;29525 -1;29616 -1;29833 -1;29879 -1;30092 -1;30183 -1;30101 -1;3019\
    2 -1;30251 -1;30287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05753 P000.0049;24526 P001.0429;24610 P001.0383;24951 P001.0407;25035 P001.0384;24952 P001.041\
    9;25036 P001.0385;27348 P001.0408;27383 P001.0386;27647 P001.0425;27703 P001.0387;27978 P001.0\
    409;28045 P001.0388;28798 P001.0420;28876 P001.0389;29516 P001.0410;29607 P001.0390;27663 P001\
    .0428;27711 P001.0432;28806 P001.0411;28884 P001.0392;27996 P001.0421;28054 P001.0433;29525 P0\
    01.0412;29616 P001.0394;29833 P001.0426;29879 P001.0395;30092 P001.0413;30183 P001.0396;30101 \
    P001.0422;30192 P001.0397;30251 P001.0414;30287 P001.0398"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02973 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1726643) 33554432, degreeTerms% "02973 1;02978 \
    -1;05765 -1;07967 -1;08000 -1;10843 -1;10104 -1;11326 -1;13259 -1;14189 -1;10170 -1;13299 -1;1\
    1407 -1;14221 -1;14633 -1;14987 -1;15032 -1;15387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02978 P000.0048;05765 P000.0049;07967 P000.0050;08000 P000.0051;10843 P000.0052;10104 P000.009\
    1;11326 P000.0054;13259 P000.0055;14189 P000.0056;10170 P000.0083;13299 P000.0058;11407 P000.0\
    059;14221 P000.0060;14633 P000.0084;14987 P000.0062;15032 P000.0082;15387 P000.0064"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02973 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-568541) 33554432, degreeTerms% "02973 1;02977 -\
    1;06492 -1;07967 -1;10244 -1;10843 -1;10500 -1;11326 -1;13692 -1;14189 -1;12700 -1;13299 -1;13\
    699 -1;14221 -1;14751 -1;14987 -1;15225 -1;15387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02977 P000.0048;06492 P000.0065;07967 P000.0050;10244 P000.0093;10843 P000.0052;10500 P000.006\
    7;11326 P000.0054;13692 P000.0088;14189 P000.0056;12700 P000.0089;13299 P000.0058;13699 P000.0\
    094;14221 P000.0060;14751 P000.0071;14987 P000.0062;15225 P000.0072;15387 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02973 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-505229) 67108864, degreeTerms% "02973 1;02976 -\
    1;06499 -1;08000 -1;10244 -1;10843 -1;12688 -1;13259 -1;13692 -1;14189 -1;10514 -1;11407 -1;13\
    699 -1;14221 -1;14836 -1;15032 -1;15225 -1;15387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02976 P000.0048;06499 P000.0073;08000 P000.0051;10244 P000.0093;10843 P000.0052;12688 P000.009\
    5;13259 P000.0055;13692 P000.0088;14189 P000.0056;10514 P000.0075;11407 P000.0059;13699 P000.0\
    094;14221 P000.0060;14836 P000.0096;15032 P000.0082;15225 P000.0072;15387 P000.0064"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02973 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-158193) 2097152, degreeTerms% "02973 1;0297\
    5 -1;08703 -1;10104 -1;10500 -1;11326 -1;12688 -1;13259 -1;13692 -1;14189 -1;13516 -1;1463\
    3 -1;14751 -1;14987 -1;14836 -1;15032 -1;15225 -1;15387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02975 P000.0048;08703 P000.0077;10104 P000.0091;10500 P000.0067;11326 P000.0054;12688 P000.009\
    5;13259 P000.0055;13692 P000.0088;14189 P000.0056;13516 P000.0078;14633 P000.0084;14751 P000.0\
    071;14987 P000.0062;14836 P000.0096;15032 P000.0082;15225 P000.0072;15387 P000.0064"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02973 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1064503) 67108864, degreeTerms% "02973 1;02974 \
    -1;08878 -1;10170 -1;12700 -1;13299 -1;10514 -1;11407 -1;13699 -1;14221 -1;13516 -1;14633 -1;1\
    4751 -1;14987 -1;14836 -1;15032 -1;15225 -1;15387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02974 P000.0048;08878 P000.0079;10170 P000.0083;12700 P000.0089;13299 P000.0058;10514 P000.007\
    5;11407 P000.0059;13699 P000.0094;14221 P000.0060;13516 P000.0078;14633 P000.0084;14751 P000.0\
    071;14987 P000.0062;14836 P000.0096;15032 P000.0082;15225 P000.0072;15387 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05759 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1192915) 33554432, degreeTerms% "05759 1;05\
    765 -1;16387 -1;17215 -1;17221 -1;18811 -1;18351 -1;19305 -1;22456 -1;23141 -1;18363 -1;22\
    463 -1;19319 -1;23147 -1;25732 -1;26399 -1;26407 -1;27266 -1;24616 -1;25038 -1;25043 -1;27\
    385 -1;27705 -1;28048 -1;28880 -1;29612 -1;27714 -1;28888 -1;28058 -1;29621 -1;29883 -1;30\
    188 -1;30197 -1;30291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05765 P000.0049;16387 P001.0367;17215 P001.0368;17221 P001.0369;18811 P001.0370;18351 R003.112\
    0;19305 P001.0372;22456 P001.0373;23141 P001.0374;18363 P001.0435;22463 P001.0376;19319 P001.0\
    377;23147 P001.0378;25732 P001.0436;26399 P001.0380;26407 P001.0431;27266 P001.0382;24616 P001\
    .0383;25038 P001.0437;25043 P001.0385;27385 P001.0438;27705 P001.0387;28048 P001.0388;28880 P0\
    01.0389;29612 P001.0390;27714 P001.0391;28888 P001.0392;28058 P001.0393;29621 P001.0394;29883 \
    P001.0395;30188 P001.0396;30197 P001.0397;30291 P001.0398"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05759 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2016049) 67108864, degreeTerms% "05759 1;05\
    764 -1;16989 -1;17215 -1;18691 -1;18811 -1;19157 -1;19305 -1;23034 -1;23141 -1;22300 -1;22\
    463 -1;23042 -1;23147 -1;26332 -1;26399 -1;27215 -1;27266 -1;24960 -1;25038 -1;27355 -1;27\
    385 -1;27981 -1;28048 -1;29521 -1;29612 -1;28810 -1;28888 -1;29530 -1;29621 -1;30097 -1;30\
    188 -1;30255 -1;30291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05764 P000.0049;16989 P001.0399;17215 P001.0368;18691 P001.0400;18811 P001.0370;19157 P001.040\
    1;19305 P001.0372;23034 P001.0402;23141 P001.0374;22300 P001.0403;22463 P001.0376;23042 P001.0\
    404;23147 P001.0378;26332 P001.0405;26399 P001.0380;27215 P001.0406;27266 P001.0382;24960 P001\
    .0407;25038 P001.0437;27355 P001.0408;27385 P001.0438;27981 P001.0409;28048 P001.0388;29521 P0\
    01.0410;29612 P001.0390;28810 P001.0411;28888 P001.0392;29530 P001.0412;29621 P001.0394;30097 \
    P001.0413;30188 P001.0396;30255 P001.0414;30291 P001.0398"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05759 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-7039) 33554432, degreeTerms% "05759 1;0576\
    3 -1;16995 -1;17221 -1;18691 -1;18811 -1;22293 -1;22456 -1;23034 -1;23141 -1;19172 -1;1931\
    9 -1;23042 -1;23147 -1;26349 -1;26407 -1;27215 -1;27266 -1;24966 -1;25043 -1;27355 -1;2738\
    5 -1;28802 -1;28880 -1;29521 -1;29612 -1;28005 -1;28058 -1;29530 -1;29621 -1;30106 -1;3019\
    7 -1;30255 -1;30291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05763 P000.0049;16995 P001.0415;17221 P001.0369;18691 P001.0400;18811 P001.0370;22293 P001.041\
    6;22456 P001.0373;23034 P001.0402;23141 P001.0374;19172 P001.0417;19319 P001.0377;23042 P001.0\
    404;23147 P001.0378;26349 P001.0418;26407 P001.0431;27215 P001.0406;27266 P001.0382;24966 P001\
    .0419;25043 P001.0385;27355 P001.0408;27385 P001.0438;28802 P001.0420;28880 P001.0389;29521 P0\
    01.0410;29612 P001.0390;28005 P001.0421;28058 P001.0393;29530 P001.0412;29621 P001.0394;30106 \
    P001.0422;30197 P001.0397;30255 P001.0414;30291 P001.0398"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05759 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-962745) 16777216, degreeTerms% "05759 1;05\
    762 -1;18162 -1;18351 -1;19157 -1;19305 -1;22293 -1;22456 -1;23034 -1;23141 -1;25704 -1;25\
    732 -1;26332 -1;26399 -1;26349 -1;26407 -1;27215 -1;27266 -1;27649 -1;27705 -1;27981 -1;28\
    048 -1;28802 -1;28880 -1;29521 -1;29612 -1;29837 -1;29883 -1;30097 -1;30188 -1;30106 -1;30\
    197 -1;30255 -1;30291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05762 P000.0049;18162 P001.0423;18351 R003.1120;19157 P001.0401;19305 P001.0372;22293 P001.041\
    6;22456 P001.0373;23034 P001.0402;23141 P001.0374;25704 P001.0424;25732 P001.0436;26332 P001.0\
    405;26399 P001.0380;26349 P001.0418;26407 P001.0431;27215 P001.0406;27266 P001.0382;27649 P001\
    .0425;27705 P001.0387;27981 P001.0409;28048 P001.0388;28802 P001.0420;28880 P001.0389;29521 P0\
    01.0410;29612 P001.0390;29837 P001.0426;29883 P001.0395;30097 P001.0413;30188 P001.0396;30106 \
    P001.0422;30197 P001.0397;30255 P001.0414;30291 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05759 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3604405) 67108864, degreeTerms% "05759 1;0\
    5761 -1;18183 -1;18363 -1;22300 -1;22463 -1;19172 -1;19319 -1;23042 -1;23147 -1;25704 -1;2\
    5732 -1;26332 -1;26399 -1;26349 -1;26407 -1;27215 -1;27266 -1;27670 -1;27714 -1;28810 -1;2\
    8888 -1;28005 -1;28058 -1;29530 -1;29621 -1;29837 -1;29883 -1;30097 -1;30188 -1;30106 -1;3\
    0197 -1;30255 -1;30291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05761 P000.0049;18183 P001.0427;18363 P001.0435;22300 P001.0403;22463 P001.0376;19172 P001.041\
    7;19319 P001.0377;23042 P001.0404;23147 P001.0378;25704 P001.0424;25732 P001.0436;26332 P001.0\
    405;26399 P001.0380;26349 P001.0418;26407 P001.0431;27215 P001.0406;27266 P001.0382;27670 P001\
    .0428;27714 P001.0391;28810 P001.0411;28888 P001.0392;28005 P001.0421;28058 P001.0393;29530 P0\
    01.0412;29621 P001.0394;29837 P001.0426;29883 P001.0395;30097 P001.0413;30188 P001.0396;30106 \
    P001.0422;30197 P001.0397;30255 P001.0414;30291 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05759 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1734799) 67108864, degreeTerms% "05759 1;0\
    5760 -1;24532 -1;24616 -1;24960 -1;25038 -1;24966 -1;25043 -1;27355 -1;27385 -1;27649 -1;2\
    7705 -1;27981 -1;28048 -1;28802 -1;28880 -1;29521 -1;29612 -1;27670 -1;27714 -1;28810 -1;2\
    8888 -1;28005 -1;28058 -1;29530 -1;29621 -1;29837 -1;29883 -1;30097 -1;30188 -1;30106 -1;3\
    0197 -1;30255 -1;30291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05760 P000.0049;24532 P001.0429;24616 P001.0383;24960 P001.0407;25038 P001.0437;24966 P001.041\
    9;25043 P001.0385;27355 P001.0408;27385 P001.0438;27649 P001.0425;27705 P001.0387;27981 P001.0\
    409;28048 P001.0388;28802 P001.0420;28880 P001.0389;29521 P001.0410;29612 P001.0390;27670 P001\
    .0428;27714 P001.0391;28810 P001.0411;28888 P001.0392;28005 P001.0421;28058 P001.0393;29530 P0\
    01.0412;29621 P001.0394;29837 P001.0426;29883 P001.0395;30097 P001.0413;30188 P001.0396;30106 \
    P001.0422;30197 P001.0397;30255 P001.0414;30291 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02994 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3240567) 67108864, degreeTerms% "02994 1;0\
    2999 -1;05772 -1;07974 -1;08021 -1;10857 -1;10111 -1;11332 -1;13266 -1;14195 -1;10156 -1;1\
    3312 -1;11420 -1;14240 -1;14626 -1;14994 -1;15044 -1;15394 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02999 P000.0048;05772 P000.0049;07974 P000.0050;08021 P000.0051;10857 P000.0052;10111 P000.009\
    1;11332 P000.0054;13266 P000.0055;14195 P000.0056;10156 P000.0083;13312 P000.0058;11420 P000.0\
    059;14240 P000.0060;14626 P000.0092;14994 P000.0062;15044 P000.0082;15394 P000.0064"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02994 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-133087) 33554432, degreeTerms% "02994 1;02998 \
    -1;06534 -1;07974 -1;10270 -1;10857 -1;10591 -1;11332 -1;13747 -1;14195 -1;12636 -1;13312 -1;1\
    3794 -1;14240 -1;14758 -1;14994 -1;15232 -1;15394 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02998 P000.0048;06534 P000.0065;07974 P000.0050;10270 P000.0066;10857 P000.0052;10591 P000.006\
    7;11332 P000.0054;13747 P000.0068;14195 P000.0056;12636 P000.0089;13312 P000.0058;13794 P000.0\
    070;14240 P000.0060;14758 P000.0071;14994 P000.0062;15232 P000.0072;15394 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02994 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1147295) 67108864, degreeTerms% "02994 1;0\
    2997 -1;06646 -1;08021 -1;10270 -1;10857 -1;12695 -1;13266 -1;13747 -1;14195 -1;10696 -1;1\
    1420 -1;13794 -1;14240 -1;14857 -1;15044 -1;15232 -1;15394 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02997 P000.0048;06646 P000.0073;08021 P000.0051;10270 P000.0066;10857 P000.0052;12695 P000.007\
    4;13266 P000.0055;13747 P000.0068;14195 P000.0056;10696 P000.0075;11420 P000.0059;13794 P000.0\
    070;14240 P000.0060;14857 P000.0076;15044 P000.0082;15232 P000.0072;15394 P000.0064"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06192


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02994 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1506143) 16777216, degreeTerms% "02994 1;02996 \
    -1;08710 -1;10111 -1;10591 -1;11332 -1;12695 -1;13266 -1;13747 -1;14195 -1;13488 -1;14626 -1;1\
    4758 -1;14994 -1;14857 -1;15044 -1;15232 -1;15394 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02996 P000.0048;08710 P000.0077;10111 P000.0091;10591 P000.0067;11332 P000.0054;12695 P000.007\
    4;13266 P000.0055;13747 P000.0068;14195 P000.0056;13488 P000.0078;14626 P000.0092;14758 P000.0\
    071;14994 P000.0062;14857 P000.0076;15044 P000.0082;15232 P000.0072;15394 P000.0064"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02994 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-487535) 33554432, degreeTerms% "02994 1;02995 -\
    1;08745 -1;10156 -1;12636 -1;13312 -1;10696 -1;11420 -1;13794 -1;14240 -1;13488 -1;14626 -1;14\
    758 -1;14994 -1;14857 -1;15044 -1;15232 -1;15394 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02995 P000.0048;08745 P000.0079;10156 P000.0083;12636 P000.0089;13312 P000.0058;10696 P000.007\
    5;11420 P000.0059;13794 P000.0070;14240 P000.0060;13488 P000.0078;14626 P000.0092;14758 P000.0\
    071;14994 P000.0062;14857 P000.0076;15044 P000.0082;15232 P000.0072;15394 P000.0064"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05766 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (17475) 8388608, degreeTerms% "05766 1;05772 \
    -1;16388 -1;17216 -1;17224 -1;18813 -1;18352 -1;19306 -1;22457 -1;23142 -1;18361 -1;22465 \
    -1;19321 -1;23150 -1;25731 -1;26400 -1;26409 -1;27267 -1;24617 -1;25039 -1;25045 -1;27386 \
    -1;27706 -1;28049 -1;28881 -1;29613 -1;27716 -1;28890 -1;28060 -1;29623 -1;29884 -1;30189 \
    -1;30199 -1;30292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05772 P000.0049;16388 P001.0367;17216 P001.0368;17224 P001.0369;18813 P001.0370;18352 R003.112\
    0;19306 P001.0372;22457 P001.0373;23142 P001.0374;18361 P001.0435;22465 P001.0376;19321 P001.0\
    377;23150 P001.0378;25731 R003.1121;26400 P001.0380;26409 P001.0431;27267 P001.0382;24617 P001\
    .0383;25039 P001.0437;25045 P001.0385;27386 P001.0438;27706 P001.0387;28049 P001.0388;28881 P0\
    01.0389;29613 P001.0390;27716 P001.0391;28890 P001.0392;28060 P001.0393;29623 P001.0394;29884 \
    P001.0395;30189 P001.0396;30199 P001.0397;30292 P001.0398"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05766 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (57739) 4194304, degreeTerms% "05766 1;05771 \
    -1;16990 -1;17216 -1;18693 -1;18813 -1;19159 -1;19306 -1;23036 -1;23142 -1;22302 -1;22465 \
    -1;23046 -1;23150 -1;26333 -1;26400 -1;27216 -1;27267 -1;24962 -1;25039 -1;27357 -1;27386 \
    -1;27982 -1;28049 -1;29522 -1;29613 -1;28812 -1;28890 -1;29532 -1;29623 -1;30098 -1;30189 \
    -1;30256 -1;30292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05771 P000.0049;16990 P001.0399;17216 P001.0368;18693 P001.0400;18813 P001.0370;19159 P001.040\
    1;19306 P001.0372;23036 P001.0402;23142 P001.0374;22302 P001.0403;22465 P001.0376;23046 P001.0\
    404;23150 P001.0378;26333 P001.0405;26400 P001.0380;27216 P001.0406;27267 P001.0382;24962 P001\
    .0407;25039 P001.0437;27357 P001.0408;27386 P001.0438;27982 P001.0409;28049 P001.0388;29522 P0\
    01.0410;29613 P001.0390;28812 P001.0411;28890 P001.0392;29532 P001.0412;29623 P001.0394;30098 \
    P001.0413;30189 P001.0396;30256 P001.0414;30292 P001.0398"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05766 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-73315) 33554432, degreeTerms% "05766 1;0577\
    0 -1;16998 -1;17224 -1;18693 -1;18813 -1;22294 -1;22457 -1;23036 -1;23142 -1;19175 -1;1932\
    1 -1;23046 -1;23150 -1;26353 -1;26409 -1;27216 -1;27267 -1;24969 -1;25045 -1;27357 -1;2738\
    6 -1;28803 -1;28881 -1;29522 -1;29613 -1;28009 -1;28060 -1;29532 -1;29623 -1;30108 -1;3019\
    9 -1;30256 -1;30292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05770 P000.0049;16998 P001.0415;17224 P001.0369;18693 P001.0400;18813 P001.0370;22294 P001.041\
    6;22457 P001.0373;23036 P001.0402;23142 P001.0374;19175 P001.0417;19321 P001.0377;23046 P001.0\
    404;23150 P001.0378;26353 P001.0418;26409 P001.0431;27216 P001.0406;27267 P001.0382;24969 P001\
    .0419;25045 P001.0385;27357 P001.0408;27386 P001.0438;28803 P001.0420;28881 P001.0389;29522 P0\
    01.0410;29613 P001.0390;28009 P001.0421;28060 P001.0393;29532 P001.0412;29623 P001.0394;30108 \
    P001.0422;30199 P001.0397;30256 P001.0414;30292 P001.0398"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05766 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (23481) 33554432, degreeTerms% "05766 1;0576\
    9 -1;18163 -1;18352 -1;19159 -1;19306 -1;22294 -1;22457 -1;23036 -1;23142 -1;25702 -1;2573\
    1 -1;26333 -1;26400 -1;26353 -1;26409 -1;27216 -1;27267 -1;27650 -1;27706 -1;27982 -1;2804\
    9 -1;28803 -1;28881 -1;29522 -1;29613 -1;29838 -1;29884 -1;30098 -1;30189 -1;30108 -1;3019\
    9 -1;30256 -1;30292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05769 P000.0049;18163 P001.0423;18352 R003.1120;19159 P001.0401;19306 P001.0372;22294 P001.041\
    6;22457 P001.0373;23036 P001.0402;23142 P001.0374;25702 P001.0424;25731 R003.1121;26333 P001.0\
    405;26400 P001.0380;26353 P001.0418;26409 P001.0431;27216 P001.0406;27267 P001.0382;27650 P001\
    .0425;27706 P001.0387;27982 P001.0409;28049 P001.0388;28803 P001.0420;28881 P001.0389;29522 P0\
    01.0410;29613 P001.0390;29838 P001.0426;29884 P001.0395;30098 P001.0413;30189 P001.0396;30108 \
    P001.0422;30199 P001.0397;30256 P001.0414;30292 P001.0398"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05766 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-338077) 16777216, degreeTerms% "05766 1;05768 -\
    1;18181 -1;18361 -1;22302 -1;22465 -1;19175 -1;19321 -1;23046 -1;23150 -1;25702 -1;25731 -1;26\
    333 -1;26400 -1;26353 -1;26409 -1;27216 -1;27267 -1;27674 -1;27716 -1;28812 -1;28890 -1;28009 \
    -1;28060 -1;29532 -1;29623 -1;29838 -1;29884 -1;30098 -1;30189 -1;30108 -1;30199 -1;30256 -1;3\
    0292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05768 P000.0049;18181 P001.0427;18361 P001.0435;22302 P001.0403;22465 P001.0376;19175 P001.041\
    7;19321 P001.0377;23046 P001.0404;23150 P001.0378;25702 P001.0424;25731 R003.1121;26333 P001.0\
    405;26400 P001.0380;26353 P001.0418;26409 P001.0431;27216 P001.0406;27267 P001.0382;27674 P001\
    .0428;27716 P001.0391;28812 P001.0411;28890 P001.0392;28009 P001.0421;28060 P001.0393;29532 P0\
    01.0412;29623 P001.0394;29838 P001.0426;29884 P001.0395;30098 P001.0413;30189 P001.0396;30108 \
    P001.0422;30199 P001.0397;30256 P001.0414;30292 P001.0398"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05766 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-500437) 33554432, degreeTerms% "05766 1;05767 -\
    1;24533 -1;24617 -1;24962 -1;25039 -1;24969 -1;25045 -1;27357 -1;27386 -1;27650 -1;27706 -1;27\
    982 -1;28049 -1;28803 -1;28881 -1;29522 -1;29613 -1;27674 -1;27716 -1;28812 -1;28890 -1;28009 \
    -1;28060 -1;29532 -1;29623 -1;29838 -1;29884 -1;30098 -1;30189 -1;30108 -1;30199 -1;30256 -1;3\
    0292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05767 P000.0049;24533 P001.0429;24617 P001.0383;24962 P001.0407;25039 P001.0437;24969 P001.041\
    9;25045 P001.0385;27357 P001.0408;27386 P001.0438;27650 P001.0425;27706 P001.0387;27982 P001.0\
    409;28049 P001.0388;28803 P001.0420;28881 P001.0389;29522 P001.0410;29613 P001.0390;27674 P001\
    .0428;27716 P001.0391;28812 P001.0411;28890 P001.0392;28009 P001.0421;28060 P001.0393;29532 P0\
    01.0412;29623 P001.0394;29838 P001.0426;29884 P001.0395;30098 P001.0413;30189 P001.0396;30108 \
    P001.0422;30199 P001.0397;30256 P001.0414;30292 P001.0398"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03015 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-93131) 8388608, degreeTerms% "03015 1;03020 -1;\
    05779 -1;07980 -1;08007 -1;10871 -1;10090 -1;11339 -1;13273 -1;14208 -1;10177 -1;13305 -1;1141\
    3 -1;14227 -1;14621 -1;15015 -1;15039 -1;15401 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03020 P000.0048;05779 P000.0049;07980 P000.0050;08007 P000.0051;10871 P000.0052;10090 P000.009\
    1;11339 P000.0054;13273 P000.0055;14208 P000.0056;10177 P000.0083;13305 P000.0058;11413 P000.0\
    059;14227 P000.0060;14621 P000.0092;15015 P000.0062;15039 P000.0082;15401 P000.0064"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03015 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-435885) 67108864, degreeTerms% "03015 1;03019 -\
    1;06632 -1;07980 -1;10274 -1;10871 -1;10647 -1;11339 -1;13761 -1;14208 -1;12723 -1;13305 -1;13\
    780 -1;14227 -1;14779 -1;15015 -1;15239 -1;15401 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03019 P000.0048;06632 P000.0065;07980 P000.0050;10274 P000.0097;10871 P000.0052;10647 P000.006\
    7;11339 P000.0054;13761 P000.0068;14208 P000.0056;12723 P000.0069;13305 P000.0058;13780 P000.0\
    094;14227 P000.0060;14779 P000.0071;15015 P000.0062;15239 P000.0072;15401 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03015 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-214413) 33554432, degreeTerms% "03015 1;03018 \
    -1;06541 -1;08007 -1;10274 -1;10871 -1;12618 -1;13273 -1;13761 -1;14208 -1;10605 -1;11413 -1;1\
    3780 -1;14227 -1;14799 -1;15039 -1;15239 -1;15401 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03018 P000.0048;06541 P000.0073;08007 P000.0051;10274 P000.0097;10871 P000.0052;12618 P000.009\
    5;13273 P000.0055;13761 P000.0068;14208 P000.0056;10605 P000.0075;11413 P000.0059;13780 P000.0\
    094;14227 P000.0060;14799 P000.0096;15039 P000.0082;15239 P000.0072;15401 P000.0064"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03015 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1362589) 67108864, degreeTerms% "03015 1;0\
    3017 -1;08668 -1;10090 -1;10647 -1;11339 -1;12618 -1;13273 -1;13761 -1;14208 -1;13469 -1;1\
    4621 -1;14779 -1;15015 -1;14799 -1;15039 -1;15239 -1;15401 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03017 P000.0048;08668 P000.0077;10090 P000.0091;10647 P000.0067;11339 P000.0054;12618 P000.009\
    5;13273 P000.0055;13761 P000.0068;14208 P000.0056;13469 P000.0078;14621 P000.0092;14779 P000.0\
    071;15015 P000.0062;14799 P000.0096;15039 P000.0082;15239 P000.0072;15401 P000.0064"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03015 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1731857) 67108864, degreeTerms% "03015 1;0\
    3016 -1;08885 -1;10177 -1;12723 -1;13305 -1;10605 -1;11413 -1;13780 -1;14227 -1;13469 -1;1\
    4621 -1;14779 -1;15015 -1;14799 -1;15039 -1;15239 -1;15401 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03016 P000.0048;08885 P000.0079;10177 P000.0083;12723 P000.0069;13305 P000.0058;10605 P000.007\
    5;11413 P000.0059;13780 P000.0094;14227 P000.0060;13469 P000.0078;14621 P000.0092;14779 P000.0\
    071;15015 P000.0062;14799 P000.0096;15039 P000.0082;15239 P000.0072;15401 P000.0064"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05773 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1085871) 67108864, degreeTerms% "05773 1;05\
    779 -1;16389 -1;17217 -1;17222 -1;18815 -1;18349 -1;19307 -1;22458 -1;23144 -1;18364 -1;22\
    464 -1;19320 -1;23148 -1;25730 -1;26403 -1;26408 -1;27268 -1;24618 -1;25041 -1;25044 -1;27\
    387 -1;27709 -1;28052 -1;28882 -1;29614 -1;27715 -1;28889 -1;28059 -1;29622 -1;29885 -1;30\
    190 -1;30198 -1;30293 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05779 P000.0049;16389 P001.0367;17217 P001.0368;17222 P001.0369;18815 P001.0370;18349 R003.112\
    0;19307 P001.0372;22458 P001.0373;23144 P001.0374;18364 P001.0435;22464 P001.0376;19320 P001.0\
    377;23148 P001.0378;25730 R003.1121;26403 P001.0380;26408 P001.0431;27268 P001.0382;24618 P001\
    .0383;25041 P001.0437;25044 P001.0385;27387 P001.0438;27709 P001.0387;28052 P001.0388;28882 P0\
    01.0389;29614 P001.0390;27715 P001.0391;28889 P001.0392;28059 P001.0393;29622 P001.0394;29885 \
    P001.0395;30190 P001.0396;30198 P001.0397;30293 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05773 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2357) 8388608, degreeTerms% "05773 1;0577\
    8 -1;16992 -1;17217 -1;18695 -1;18815 -1;19160 -1;19307 -1;23038 -1;23144 -1;22301 -1;2246\
    4 -1;23044 -1;23148 -1;26336 -1;26403 -1;27217 -1;27268 -1;24963 -1;25041 -1;27359 -1;2738\
    7 -1;27985 -1;28052 -1;29523 -1;29614 -1;28811 -1;28889 -1;29531 -1;29622 -1;30099 -1;3019\
    0 -1;30257 -1;30293 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05778 P000.0049;16992 P001.0399;17217 P001.0368;18695 P001.0400;18815 P001.0370;19160 P001.040\
    1;19307 P001.0372;23038 P001.0402;23144 P001.0374;22301 P001.0403;22464 P001.0376;23044 P001.0\
    404;23148 P001.0378;26336 P001.0405;26403 P001.0380;27217 P001.0406;27268 P001.0382;24963 P001\
    .0407;25041 P001.0437;27359 P001.0408;27387 P001.0438;27985 P001.0409;28052 P001.0388;29523 P0\
    01.0410;29614 P001.0390;28811 P001.0411;28889 P001.0392;29531 P001.0412;29622 P001.0394;30099 \
    P001.0413;30190 P001.0396;30257 P001.0414;30293 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05773 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (54741) 2097152, degreeTerms% "05773 1;0577\
    7 -1;16996 -1;17222 -1;18695 -1;18815 -1;22295 -1;22458 -1;23038 -1;23144 -1;19174 -1;1932\
    0 -1;23044 -1;23148 -1;26350 -1;26408 -1;27217 -1;27268 -1;24968 -1;25044 -1;27359 -1;2738\
    7 -1;28804 -1;28882 -1;29523 -1;29614 -1;28006 -1;28059 -1;29531 -1;29622 -1;30107 -1;3019\
    8 -1;30257 -1;30293 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05777 P000.0049;16996 P001.0415;17222 P001.0369;18695 P001.0400;18815 P001.0370;22295 P001.041\
    6;22458 P001.0373;23038 P001.0402;23144 P001.0374;19174 P001.0417;19320 P001.0377;23044 P001.0\
    404;23148 P001.0378;26350 P001.0418;26408 P001.0431;27217 P001.0406;27268 P001.0382;24968 P001\
    .0419;25044 P001.0385;27359 P001.0408;27387 P001.0438;28804 P001.0420;28882 P001.0389;29523 P0\
    01.0410;29614 P001.0390;28006 P001.0421;28059 P001.0393;29531 P001.0412;29622 P001.0394;30107 \
    P001.0422;30198 P001.0397;30257 P001.0414;30293 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06192
end
end

/- ENReplay.Batches.Degree.B0097 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06208


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05773 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1601075) 67108864, degreeTerms% "05773 1;05\
    776 -1;18160 -1;18349 -1;19160 -1;19307 -1;22295 -1;22458 -1;23038 -1;23144 -1;25700 -1;25\
    730 -1;26336 -1;26403 -1;26350 -1;26408 -1;27217 -1;27268 -1;27653 -1;27709 -1;27985 -1;28\
    052 -1;28804 -1;28882 -1;29523 -1;29614 -1;29839 -1;29885 -1;30099 -1;30190 -1;30107 -1;30\
    198 -1;30257 -1;30293 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05776 P000.0049;18160 P001.0423;18349 R003.1120;19160 P001.0401;19307 P001.0372;22295 P001.041\
    6;22458 P001.0373;23038 P001.0402;23144 P001.0374;25700 P001.0424;25730 R003.1121;26336 P001.0\
    405;26403 P001.0380;26350 P001.0418;26408 P001.0431;27217 P001.0406;27268 P001.0382;27653 P001\
    .0425;27709 P001.0387;27985 P001.0409;28052 P001.0388;28804 P001.0420;28882 P001.0389;29523 P0\
    01.0410;29614 P001.0390;29839 P001.0426;29885 P001.0395;30099 P001.0413;30190 P001.0396;30107 \
    P001.0422;30198 P001.0397;30257 P001.0414;30293 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05773 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1311705) 67108864, degreeTerms% "05773 1;05\
    775 -1;18184 -1;18364 -1;22301 -1;22464 -1;19174 -1;19320 -1;23044 -1;23148 -1;25700 -1;25\
    730 -1;26336 -1;26403 -1;26350 -1;26408 -1;27217 -1;27268 -1;27671 -1;27715 -1;28811 -1;28\
    889 -1;28006 -1;28059 -1;29531 -1;29622 -1;29839 -1;29885 -1;30099 -1;30190 -1;30107 -1;30\
    198 -1;30257 -1;30293 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05775 P000.0049;18184 P001.0427;18364 P001.0435;22301 P001.0403;22464 P001.0376;19174 P001.041\
    7;19320 P001.0377;23044 P001.0404;23148 P001.0378;25700 P001.0424;25730 R003.1121;26336 P001.0\
    405;26403 P001.0380;26350 P001.0418;26408 P001.0431;27217 P001.0406;27268 P001.0382;27671 P001\
    .0428;27715 P001.0391;28811 P001.0411;28889 P001.0392;28006 P001.0421;28059 P001.0393;29531 P0\
    01.0412;29622 P001.0394;29839 P001.0426;29885 P001.0395;30099 P001.0413;30190 P001.0396;30107 \
    P001.0422;30198 P001.0397;30257 P001.0414;30293 P001.0398"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05773 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-87669) 33554432, degreeTerms% "05773 1;0577\
    4 -1;24534 -1;24618 -1;24963 -1;25041 -1;24968 -1;25044 -1;27359 -1;27387 -1;27653 -1;2770\
    9 -1;27985 -1;28052 -1;28804 -1;28882 -1;29523 -1;29614 -1;27671 -1;27715 -1;28811 -1;2888\
    9 -1;28006 -1;28059 -1;29531 -1;29622 -1;29839 -1;29885 -1;30099 -1;30190 -1;30107 -1;3019\
    8 -1;30257 -1;30293 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05774 P000.0049;24534 P001.0429;24618 P001.0383;24963 P001.0407;25041 P001.0437;24968 P001.041\
    9;25044 P001.0385;27359 P001.0408;27387 P001.0438;27653 P001.0425;27709 P001.0387;27985 P001.0\
    409;28052 P001.0388;28804 P001.0420;28882 P001.0389;29523 P001.0410;29614 P001.0390;27671 P001\
    .0428;27715 P001.0391;28811 P001.0411;28889 P001.0392;28006 P001.0421;28059 P001.0393;29531 P0\
    01.0412;29622 P001.0394;29839 P001.0426;29885 P001.0395;30099 P001.0413;30190 P001.0396;30107 \
    P001.0422;30198 P001.0397;30257 P001.0414;30293 P001.0398"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05780 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-716735) 67108864, degreeTerms% "05780 1;05784 -\
    1;16390 -1;17225 -2;18816 -1;18365 -2;19322 -2;22467 -2;23151 -2;25733 -1;26410 -2;27269 -1;24\
    608 -1;25034 -2;27382 -1;27710 -2;28053 -2;28891 -2;29624 -2;29886 -1;30200 -2;30294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05784 P000.0049;16390 P001.0367;17225 P001.0368;17225 P001.0369;18816 P001.0370;18365 P001.037\
    1;19322 P001.0372;22467 P001.0373;23151 P001.0374;18365 P001.0375;22467 P001.0376;19322 P001.0\
    377;23151 P001.0378;25733 R003.1121;26410 P001.0380;26410 P001.0431;27269 P001.0382;24608 P001\
    .0383;25034 P001.0384;25034 P001.0385;27382 P001.0386;27710 P001.0387;28053 P001.0388;28891 P0\
    01.0389;29624 P001.0390;27710 P001.0432;28891 P001.0392;28053 P001.0433;29624 P001.0394;29886 \
    P001.0395;30200 P001.0396;30200 P001.0397;30294 P001.0398"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05780 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1034771) 67108864, degreeTerms% "05780 1;05783 \
    -1;16999 -1;17225 -1;18696 -1;18816 -1;19177 -1;19322 -1;23048 -2;23151 -2;22305 -1;22467 -1;2\
    6354 -1;26410 -1;27218 -1;27269 -1;24950 -1;25034 -1;27347 -1;27382 -1;27995 -1;28053 -1;2953\
    3 -2;29624 -2;28813 -1;28891 -1;30109 -1;30200 -1;30258 -1;30294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05783 P001.0434;16999 P001.0399;17225 P001.0368;18696 P001.0400;18816 P001.0370;19177 P001.040\
    1;19322 P001.0372;23048 P001.0402;23151 P001.0374;22305 P001.0403;22467 P001.0376;23048 P001.0\
    404;23151 P001.0378;26354 P001.0405;26410 P001.0380;27218 P001.0406;27269 P001.0382;24950 P001\
    .0407;25034 P001.0384;27347 P001.0408;27382 P001.0386;27995 P001.0409;28053 P001.0388;29533 P0\
    01.0410;29624 P001.0390;28813 P001.0411;28891 P001.0392;29533 P001.0412;29624 P001.0394;30109 \
    P001.0413;30200 P001.0396;30258 P001.0414;30294 P001.0398"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05780 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1034771) 67108864, degreeTerms% "05780 1;05783 \
    -1;16999 -1;17225 -1;18696 -1;18816 -1;22305 -1;22467 -1;23048 -2;23151 -2;19177 -1;19322 -1;2\
    6354 -1;26410 -1;27218 -1;27269 -1;24950 -1;25034 -1;27347 -1;27382 -1;28813 -1;28891 -1;2953\
    3 -2;29624 -2;27995 -1;28053 -1;30109 -1;30200 -1;30258 -1;30294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05783 P001.0434;16999 P001.0399;17225 P001.0368;18696 P001.0400;18816 P001.0370;19177 P001.040\
    1;19322 P001.0372;23048 P001.0402;23151 P001.0374;22305 P001.0403;22467 P001.0376;23048 P001.0\
    404;23151 P001.0378;26354 P001.0405;26410 P001.0380;27218 P001.0406;27269 P001.0382;24950 P001\
    .0407;25034 P001.0384;27347 P001.0408;27382 P001.0386;27995 P001.0409;28053 P001.0388;29533 P0\
    01.0410;29624 P001.0390;28813 P001.0411;28891 P001.0392;29533 P001.0412;29624 P001.0394;30109 \
    P001.0413;30200 P001.0396;30258 P001.0414;30294 P001.0398"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05780 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-116571) 16777216, degreeTerms% "05780 1;05782 -\
    1;18185 -1;18365 -1;19177 -1;19322 -1;22305 -1;22467 -1;23048 -1;23151 -1;25713 -1;25733 -1;26\
    354 -2;26410 -2;27218 -1;27269 -1;27662 -1;27710 -1;27995 -1;28053 -1;28813 -1;28891 -1;29533 \
    -1;29624 -1;29840 -1;29886 -1;30109 -2;30200 -2;30258 -1;30294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05782 P001.0434;18185 P001.0423;18365 P001.0371;19177 P001.0401;19322 P001.0372;22305 P001.041\
    6;22467 P001.0373;23048 P001.0402;23151 P001.0374;25713 P001.0424;25733 R003.1121;26354 P001.0\
    405;26410 P001.0380;26354 P001.0418;26410 P001.0431;27218 P001.0406;27269 P001.0382;27662 P001\
    .0425;27710 P001.0387;27995 P001.0409;28053 P001.0388;28813 P001.0420;28891 P001.0389;29533 P0\
    01.0410;29624 P001.0390;29840 P001.0426;29886 P001.0395;30109 P001.0413;30200 P001.0396;30109 \
    P001.0422;30200 P001.0397;30258 P001.0414;30294 P001.0398"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05780 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-116571) 16777216, degreeTerms% "05780 1;05782 -\
    1;18185 -1;18365 -1;22305 -1;22467 -1;19177 -1;19322 -1;23048 -1;23151 -1;25713 -1;25733 -1;26\
    354 -2;26410 -2;27218 -1;27269 -1;27662 -1;27710 -1;28813 -1;28891 -1;27995 -1;28053 -1;29533 \
    -1;29624 -1;29840 -1;29886 -1;30109 -2;30200 -2;30258 -1;30294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05782 P001.0434;18185 P001.0423;18365 P001.0371;19177 P001.0401;19322 P001.0372;22305 P001.041\
    6;22467 P001.0373;23048 P001.0402;23151 P001.0374;25713 P001.0424;25733 R003.1121;26354 P001.0\
    405;26410 P001.0380;26354 P001.0418;26410 P001.0431;27218 P001.0406;27269 P001.0382;27662 P001\
    .0425;27710 P001.0387;27995 P001.0409;28053 P001.0388;28813 P001.0420;28891 P001.0389;29533 P0\
    01.0410;29624 P001.0390;29840 P001.0426;29886 P001.0395;30109 P001.0413;30200 P001.0396;30109 \
    P001.0422;30200 P001.0397;30258 P001.0414;30294 P001.0398"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05780 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-253875) 33554432, degreeTerms% "05780 1;05781 -\
    1;24525 -1;24608 -1;24950 -2;25034 -2;27347 -1;27382 -1;27662 -2;27710 -2;27995 -2;28053 -2;28\
    813 -2;28891 -2;29533 -2;29624 -2;29840 -1;29886 -1;30109 -2;30200 -2;30258 -1;30294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05781 P000.0049;24525 P001.0429;24608 P001.0383;24950 P001.0407;25034 P001.0384;24950 P001.041\
    9;25034 P001.0385;27347 P001.0408;27382 P001.0386;27662 P001.0425;27710 P001.0387;27995 P001.0\
    409;28053 P001.0388;28813 P001.0420;28891 P001.0389;29533 P001.0410;29624 P001.0390;27662 P001\
    .0428;27710 P001.0432;28813 P001.0411;28891 P001.0392;27995 P001.0421;28053 P001.0433;29533 P0\
    01.0412;29624 P001.0394;29840 P001.0426;29886 P001.0395;30109 P001.0413;30200 P001.0396;30109 \
    P001.0422;30200 P001.0397;30258 P001.0414;30294 P001.0398"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05785 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-184047) 67108864, degreeTerms% "05785 1;05789 -\
    1;16392 -1;17226 -2;18817 -1;18366 -2;19323 -2;22468 -2;23152 -2;25734 -1;26412 -2;27272 -1;24\
    611 -1;25037 -2;27384 -1;27712 -2;28056 -2;28895 -2;29629 -2;29889 -1;30205 -2;30296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05789 P000.0049;16392 P001.0367;17226 P001.0368;17226 P001.0369;18817 P001.0370;18366 P001.037\
    1;19323 P001.0372;22468 P001.0373;23152 P001.0374;18366 P001.0375;22468 P001.0376;19323 P001.0\
    377;23152 P001.0378;25734 P001.0430;26412 P001.0380;26412 P001.0431;27272 P001.0382;24611 P001\
    .0383;25037 P001.0384;25037 P001.0385;27384 P001.0386;27712 P001.0387;28056 P001.0388;28895 P0\
    01.0389;29629 P001.0390;27712 P001.0432;28895 P001.0392;28056 P001.0433;29629 P001.0394;29889 \
    P001.0395;30205 P001.0396;30205 P001.0397;30296 P001.0398"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05785 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-271477) 33554432, degreeTerms% "05785 1;05788 \
    -1;17000 -1;17226 -1;18697 -1;18817 -1;19178 -1;19323 -1;23049 -2;23152 -2;22306 -1;22468 -1;2\
    6356 -1;26412 -1;27221 -1;27272 -1;24953 -1;25037 -1;27349 -1;27384 -1;27998 -1;28056 -1;2953\
    8 -2;29629 -2;28817 -1;28895 -1;30114 -1;30205 -1;30260 -1;30296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05788 P001.0434;17000 P001.0399;17226 P001.0368;18697 P001.0400;18817 P001.0370;19178 P001.040\
    1;19323 P001.0372;23049 P001.0402;23152 P001.0374;22306 P001.0403;22468 P001.0376;23049 P001.0\
    404;23152 P001.0378;26356 P001.0405;26412 P001.0380;27221 P001.0406;27272 P001.0382;24953 P001\
    .0407;25037 P001.0384;27349 P001.0408;27384 P001.0386;27998 P001.0409;28056 P001.0388;29538 P0\
    01.0410;29629 P001.0390;28817 P001.0411;28895 P001.0392;29538 P001.0412;29629 P001.0394;30114 \
    P001.0413;30205 P001.0396;30260 P001.0414;30296 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05785 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-271477) 33554432, degreeTerms% "05785 1;05788 \
    -1;17000 -1;17226 -1;18697 -1;18817 -1;22306 -1;22468 -1;23049 -2;23152 -2;19178 -1;19323 -1;2\
    6356 -1;26412 -1;27221 -1;27272 -1;24953 -1;25037 -1;27349 -1;27384 -1;28817 -1;28895 -1;2953\
    8 -2;29629 -2;27998 -1;28056 -1;30114 -1;30205 -1;30260 -1;30296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05788 P001.0434;17000 P001.0399;17226 P001.0368;18697 P001.0400;18817 P001.0370;19178 P001.040\
    1;19323 P001.0372;23049 P001.0402;23152 P001.0374;22306 P001.0403;22468 P001.0376;23049 P001.0\
    404;23152 P001.0378;26356 P001.0405;26412 P001.0380;27221 P001.0406;27272 P001.0382;24953 P001\
    .0407;25037 P001.0384;27349 P001.0408;27384 P001.0386;27998 P001.0409;28056 P001.0388;29538 P0\
    01.0410;29629 P001.0390;28817 P001.0411;28895 P001.0392;29538 P001.0412;29629 P001.0394;30114 \
    P001.0413;30205 P001.0396;30260 P001.0414;30296 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05785 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3332009) 67108864, degreeTerms% "05785 1;0\
    5787 -1;18188 -1;18366 -1;19178 -1;19323 -1;22306 -1;22468 -1;23049 -1;23152 -1;25716 -1;2\
    5734 -1;26356 -2;26412 -2;27221 -1;27272 -1;27664 -1;27712 -1;27998 -1;28056 -1;28817 -1;2\
    8895 -1;29538 -1;29629 -1;29843 -1;29889 -1;30114 -2;30205 -2;30260 -1;30296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05787 P001.0434;18188 P001.0423;18366 P001.0371;19178 P001.0401;19323 P001.0372;22306 P001.041\
    6;22468 P001.0373;23049 P001.0402;23152 P001.0374;25716 P001.0424;25734 P001.0430;26356 P001.0\
    405;26412 P001.0380;26356 P001.0418;26412 P001.0431;27221 P001.0406;27272 P001.0382;27664 P001\
    .0425;27712 P001.0387;27998 P001.0409;28056 P001.0388;28817 P001.0420;28895 P001.0389;29538 P0\
    01.0410;29629 P001.0390;29843 P001.0426;29889 P001.0395;30114 P001.0413;30205 P001.0396;30114 \
    P001.0422;30205 P001.0397;30260 P001.0414;30296 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05785 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3332009) 67108864, degreeTerms% "05785 1;0\
    5787 -1;18188 -1;18366 -1;22306 -1;22468 -1;19178 -1;19323 -1;23049 -1;23152 -1;25716 -1;2\
    5734 -1;26356 -2;26412 -2;27221 -1;27272 -1;27664 -1;27712 -1;28817 -1;28895 -1;27998 -1;2\
    8056 -1;29538 -1;29629 -1;29843 -1;29889 -1;30114 -2;30205 -2;30260 -1;30296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05787 P001.0434;18188 P001.0423;18366 P001.0371;19178 P001.0401;19323 P001.0372;22306 P001.041\
    6;22468 P001.0373;23049 P001.0402;23152 P001.0374;25716 P001.0424;25734 P001.0430;26356 P001.0\
    405;26412 P001.0380;26356 P001.0418;26412 P001.0431;27221 P001.0406;27272 P001.0382;27664 P001\
    .0425;27712 P001.0387;27998 P001.0409;28056 P001.0388;28817 P001.0420;28895 P001.0389;29538 P0\
    01.0410;29629 P001.0390;29843 P001.0426;29889 P001.0395;30114 P001.0413;30205 P001.0396;30114 \
    P001.0422;30205 P001.0397;30260 P001.0414;30296 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05785 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (154433) 67108864, degreeTerms% "05785 1;05786 -\
    1;24527 -1;24611 -1;24953 -2;25037 -2;27349 -1;27384 -1;27664 -2;27712 -2;27998 -2;28056 -2;28\
    817 -2;28895 -2;29538 -2;29629 -2;29843 -1;29889 -1;30114 -2;30205 -2;30260 -1;30296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05786 P000.0049;24527 P001.0429;24611 P001.0383;24953 P001.0407;25037 P001.0384;24953 P001.041\
    9;25037 P001.0385;27349 P001.0408;27384 P001.0386;27664 P001.0425;27712 P001.0387;27998 P001.0\
    409;28056 P001.0388;28817 P001.0420;28895 P001.0389;29538 P001.0410;29629 P001.0390;27664 P001\
    .0428;27712 P001.0432;28817 P001.0411;28895 P001.0392;27998 P001.0421;28056 P001.0433;29538 P0\
    01.0412;29629 P001.0394;29843 P001.0426;29889 P001.0395;30114 P001.0413;30205 P001.0396;30114 \
    P001.0422;30205 P001.0397;30260 P001.0414;30296 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05790 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1427695) 67108864, degreeTerms% "05790 1;0\
    5796 -1;16393 -1;17227 -1;17228 -1;18819 -1;18367 -1;19324 -1;22469 -1;23153 -1;18366 -1;2\
    2470 -1;19325 -1;23155 -1;25734 -1;26413 -1;26414 -1;27273 -1;24612 -1;25039 -1;25040 -1;2\
    7386 -1;27713 -1;28057 -1;28896 -1;29630 -1;27716 -1;28897 -1;28060 -1;29631 -1;29890 -1;3\
    0206 -1;30207 -1;30297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05796 P000.0049;16393 P001.0367;17227 P001.0368;17228 P001.0369;18819 P001.0370;18367 P001.037\
    1;19324 P001.0372;22469 P001.0373;23153 P001.0374;18366 P001.0435;22470 P001.0376;19325 P001.0\
    377;23155 P001.0378;25734 P001.0439;26413 P001.0380;26414 P001.0431;27273 P001.0382;24612 P001\
    .0383;25039 P001.0384;25040 P001.0385;27386 P001.0386;27713 P001.0387;28057 P001.0388;28896 P0\
    01.0389;29630 P001.0390;27716 P001.0432;28897 P001.0392;28060 P001.0433;29631 P001.0394;29890 \
    P001.0395;30206 P001.0396;30207 P001.0397;30297 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06224


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05790 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-408227) 16777216, degreeTerms% "05790 1;05795 -\
    1;17001 -1;17227 -1;18699 -1;18819 -1;19180 -1;19324 -1;23051 -1;23153 -1;22308 -1;22470 -1;23\
    053 -1;23155 -1;26357 -1;26413 -1;27222 -1;27273 -1;24955 -1;25039 -1;27351 -1;27386 -1;27999 \
    -1;28057 -1;29539 -1;29630 -1;28819 -1;28897 -1;29540 -1;29631 -1;30115 -1;30206 -1;30261 -1;3\
    0297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05795 P000.0049;17001 P001.0399;17227 P001.0368;18699 P001.0400;18819 P001.0370;19180 P001.040\
    1;19324 P001.0372;23051 P001.0402;23153 P001.0374;22308 P001.0403;22470 P001.0376;23053 P001.0\
    404;23155 P001.0378;26357 P001.0405;26413 P001.0380;27222 P001.0406;27273 P001.0382;24955 P001\
    .0407;25039 P001.0384;27351 P001.0408;27386 P001.0386;27999 P001.0409;28057 P001.0388;29539 P0\
    01.0410;29630 P001.0390;28819 P001.0411;28897 P001.0392;29540 P001.0412;29631 P001.0394;30115 \
    P001.0413;30206 P001.0396;30261 P001.0414;30297 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05790 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-487821) 33554432, degreeTerms% "05790 1;05794 -\
    1;17003 -1;17228 -1;18699 -1;18819 -1;22307 -1;22469 -1;23051 -1;23153 -1;19181 -1;19325 -1;23\
    053 -1;23155 -1;26360 -1;26414 -1;27222 -1;27273 -1;24956 -1;25040 -1;27351 -1;27386 -1;28818 \
    -1;28896 -1;29539 -1;29630 -1;28002 -1;28060 -1;29540 -1;29631 -1;30116 -1;30207 -1;30261 -1;3\
    0297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05794 P000.0049;17003 P001.0415;17228 P001.0369;18699 P001.0400;18819 P001.0370;22307 P001.041\
    6;22469 P001.0373;23051 P001.0402;23153 P001.0374;19181 P001.0417;19325 P001.0377;23053 P001.0\
    404;23155 P001.0378;26360 P001.0418;26414 P001.0431;27222 P001.0406;27273 P001.0382;24956 P001\
    .0419;25040 P001.0385;27351 P001.0408;27386 P001.0386;28818 P001.0420;28896 P001.0389;29539 P0\
    01.0410;29630 P001.0390;28002 P001.0421;28060 P001.0433;29540 P001.0412;29631 P001.0394;30116 \
    P001.0422;30207 P001.0397;30261 P001.0414;30297 P001.0398"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05790 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2512693) 33554432, degreeTerms% "05790 1;05\
    793 -1;18189 -1;18367 -1;19180 -1;19324 -1;22307 -1;22469 -1;23051 -1;23153 -1;25714 -1;25\
    734 -1;26357 -1;26413 -1;26360 -1;26414 -1;27222 -1;27273 -1;27665 -1;27713 -1;27999 -1;28\
    057 -1;28818 -1;28896 -1;29539 -1;29630 -1;29844 -1;29890 -1;30115 -1;30206 -1;30116 -1;30\
    207 -1;30261 -1;30297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05793 P000.0049;18189 P001.0423;18367 P001.0371;19180 P001.0401;19324 P001.0372;22307 P001.041\
    6;22469 P001.0373;23051 P001.0402;23153 P001.0374;25714 P001.0440;25734 P001.0439;26357 P001.0\
    405;26413 P001.0380;26360 P001.0418;26414 P001.0431;27222 P001.0406;27273 P001.0382;27665 P001\
    .0425;27713 P001.0387;27999 P001.0409;28057 P001.0388;28818 P001.0420;28896 P001.0389;29539 P0\
    01.0410;29630 P001.0390;29844 P001.0426;29890 P001.0395;30115 P001.0413;30206 P001.0396;30116 \
    P001.0422;30207 P001.0397;30261 P001.0414;30297 P001.0398"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05790 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1043467) 33554432, degreeTerms% "05790 1;05\
    792 -1;18186 -1;18366 -1;22308 -1;22470 -1;19181 -1;19325 -1;23053 -1;23155 -1;25714 -1;25\
    734 -1;26357 -1;26413 -1;26360 -1;26414 -1;27222 -1;27273 -1;27668 -1;27716 -1;28819 -1;28\
    897 -1;28002 -1;28060 -1;29540 -1;29631 -1;29844 -1;29890 -1;30115 -1;30206 -1;30116 -1;30\
    207 -1;30261 -1;30297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05792 P000.0049;18186 P001.0427;18366 P001.0435;22308 P001.0403;22470 P001.0376;19181 P001.041\
    7;19325 P001.0377;23053 P001.0404;23155 P001.0378;25714 P001.0440;25734 P001.0439;26357 P001.0\
    405;26413 P001.0380;26360 P001.0418;26414 P001.0431;27222 P001.0406;27273 P001.0382;27668 P001\
    .0428;27716 P001.0432;28819 P001.0411;28897 P001.0392;28002 P001.0421;28060 P001.0433;29540 P0\
    01.0412;29631 P001.0394;29844 P001.0426;29890 P001.0395;30115 P001.0413;30206 P001.0396;30116 \
    P001.0422;30207 P001.0397;30261 P001.0414;30297 P001.0398"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05790 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-181985) 8388608, degreeTerms% "05790 1;0579\
    1 -1;24528 -1;24612 -1;24955 -1;25039 -1;24956 -1;25040 -1;27351 -1;27386 -1;27665 -1;2771\
    3 -1;27999 -1;28057 -1;28818 -1;28896 -1;29539 -1;29630 -1;27668 -1;27716 -1;28819 -1;2889\
    7 -1;28002 -1;28060 -1;29540 -1;29631 -1;29844 -1;29890 -1;30115 -1;30206 -1;30116 -1;3020\
    7 -1;30261 -1;30297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05791 P000.0049;24528 P001.0429;24612 P001.0383;24955 P001.0407;25039 P001.0384;24956 P001.041\
    9;25040 P001.0385;27351 P001.0408;27386 P001.0386;27665 P001.0425;27713 P001.0387;27999 P001.0\
    409;28057 P001.0388;28818 P001.0420;28896 P001.0389;29539 P001.0410;29630 P001.0390;27668 P001\
    .0428;27716 P001.0432;28819 P001.0411;28897 P001.0392;28002 P001.0421;28060 P001.0433;29540 P0\
    01.0412;29631 P001.0394;29844 P001.0426;29890 P001.0395;30115 P001.0413;30206 P001.0396;30116 \
    P001.0422;30207 P001.0397;30261 P001.0414;30297 P001.0398"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03030 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-664801) 67108864, degreeTerms% "03030 1;03033 -\
    1;05801 -1;08027 -2;10876 -1;10184 -2;11427 -2;13324 -2;14247 -2;14638 -1;15075 -2;15405 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03033 P000.0080;05801 P000.0049;08027 P000.0050;08027 P000.0051;10876 P000.0052;10184 P000.005\
    3;11427 P000.0054;13324 P000.0055;14247 P000.0056;10184 P000.0057;13324 P000.0058;11427 P000.0\
    059;14247 P000.0060;14638 P000.0081;15075 P000.0062;15075 P000.0082;15405 R003.1124"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03030 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-123421) 16777216, degreeTerms% "03030 1;03032 -\
    1;06464 -1;08027 -1;10219 -1;10876 -1;10479 -1;11427 -1;13666 -2;14247 -2;12675 -1;13324 -1;14\
    831 -1;15075 -1;15243 -1;15405 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03032 P000.0080;06464 P000.0065;08027 P000.0050;10219 P000.0097;10876 P000.0052;10479 P000.006\
    7;11427 P000.0054;13666 P000.0088;14247 P000.0056;12675 P000.0089;13324 P000.0058;13666 P000.0\
    094;14247 P000.0060;14831 P000.0090;15075 P000.0062;15243 R003.1125;15405 R003.1124"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03030 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-123421) 16777216, degreeTerms% "03030 1;03032 -\
    1;06464 -1;08027 -1;10219 -1;10876 -1;12675 -1;13324 -1;13666 -2;14247 -2;10479 -1;11427 -1;14\
    831 -1;15075 -1;15243 -1;15405 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03032 P000.0080;06464 P000.0065;08027 P000.0050;10219 P000.0097;10876 P000.0052;10479 P000.006\
    7;11427 P000.0054;13666 P000.0088;14247 P000.0056;12675 P000.0089;13324 P000.0058;13666 P000.0\
    094;14247 P000.0060;14831 P000.0090;15075 P000.0062;15243 R003.1125;15405 R003.1124"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03030 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-628943) 67108864, degreeTerms% "03030 1;03031 -\
    1;08892 -1;10184 -1;10479 -1;11427 -1;12675 -1;13324 -1;13666 -1;14247 -1;13621 -1;14638 -1;14\
    831 -2;15075 -2;15243 -1;15405 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03031 P000.0080;08892 P000.0077;10184 P000.0053;10479 P000.0067;11427 P000.0054;12675 P000.009\
    5;13324 P000.0055;13666 P000.0088;14247 P000.0056;13621 P000.0078;14638 P000.0081;14831 P000.0\
    090;15075 P000.0062;14831 P000.0096;15075 P000.0082;15243 R003.1125;15405 R003.1124"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03030 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-628943) 67108864, degreeTerms% "03030 1;03031 -\
    1;08892 -1;10184 -1;12675 -1;13324 -1;10479 -1;11427 -1;13666 -1;14247 -1;13621 -1;14638 -1;14\
    831 -2;15075 -2;15243 -1;15405 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03031 P000.0080;08892 P000.0077;10184 P000.0053;10479 P000.0067;11427 P000.0054;12675 P000.009\
    5;13324 P000.0055;13666 P000.0088;14247 P000.0056;13621 P000.0078;14638 P000.0081;14831 P000.0\
    090;15075 P000.0062;14831 P000.0096;15075 P000.0082;15243 R003.1125;15405 R003.1124"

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
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05797 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-6103) 2097152, degreeTerms% "05797 1;05801 -1;\
    16394 -1;17229 -2;18820 -1;18368 -2;19326 -2;22472 -2;23156 -2;25735 -1;26419 -2;27286 -1;2462\
    0 -1;25046 -2;27388 -1;27717 -2;28065 -2;28913 -2;29654 -2;29900 -1;30230 -2;30298 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05801 P000.0049;16394 P001.0367;17229 P001.0368;17229 P001.0369;18820 P001.0370;18368 P001.037\
    1;19326 P001.0372;22472 P001.0373;23156 P001.0374;18368 P001.0375;22472 P001.0376;19326 P001.0\
    377;23156 P001.0378;25735 P001.0430;26419 P001.0380;26419 P001.0431;27286 P001.0382;24620 P001\
    .0383;25046 P001.0384;25046 P001.0385;27388 P001.0386;27717 P001.0387;28065 P001.0388;28913 P0\
    01.0389;29654 P001.0390;27717 P001.0432;28913 P001.0392;28065 P001.0433;29654 P001.0394;29900 \
    P001.0395;30230 P001.0396;30230 P001.0397;30298 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05797 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (72471) 8388608, degreeTerms% "05797 1;0580\
    0 -1;17004 -1;17229 -1;18700 -1;18820 -1;19183 -1;19326 -1;23055 -2;23156 -2;22311 -1;2247\
    2 -1;26367 -1;26419 -1;27235 -1;27286 -1;24971 -1;25046 -1;27361 -1;27388 -1;28016 -1;2806\
    5 -1;29563 -2;29654 -2;28835 -1;28913 -1;30139 -1;30230 -1;30262 -1;30298 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05800 P001.0434;17004 P001.0399;17229 P001.0368;18700 P001.0400;18820 P001.0370;19183 P001.040\
    1;19326 P001.0372;23055 P001.0402;23156 P001.0374;22311 P001.0403;22472 P001.0376;23055 P001.0\
    404;23156 P001.0378;26367 P001.0405;26419 P001.0380;27235 P001.0406;27286 P001.0382;24971 P001\
    .0407;25046 P001.0384;27361 P001.0408;27388 P001.0386;28016 P001.0409;28065 P001.0388;29563 P0\
    01.0410;29654 P001.0390;28835 P001.0411;28913 P001.0392;29563 P001.0412;29654 P001.0394;30139 \
    P001.0413;30230 P001.0396;30262 P001.0414;30298 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05797 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (72471) 8388608, degreeTerms% "05797 1;0580\
    0 -1;17004 -1;17229 -1;18700 -1;18820 -1;22311 -1;22472 -1;23055 -2;23156 -2;19183 -1;1932\
    6 -1;26367 -1;26419 -1;27235 -1;27286 -1;24971 -1;25046 -1;27361 -1;27388 -1;28835 -1;2891\
    3 -1;29563 -2;29654 -2;28016 -1;28065 -1;30139 -1;30230 -1;30262 -1;30298 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05800 P001.0434;17004 P001.0399;17229 P001.0368;18700 P001.0400;18820 P001.0370;19183 P001.040\
    1;19326 P001.0372;23055 P001.0402;23156 P001.0374;22311 P001.0403;22472 P001.0376;23055 P001.0\
    404;23156 P001.0378;26367 P001.0405;26419 P001.0380;27235 P001.0406;27286 P001.0382;24971 P001\
    .0407;25046 P001.0384;27361 P001.0408;27388 P001.0386;28016 P001.0409;28065 P001.0388;29563 P0\
    01.0410;29654 P001.0390;28835 P001.0411;28913 P001.0392;29563 P001.0412;29654 P001.0394;30139 \
    P001.0413;30230 P001.0396;30262 P001.0414;30298 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05797 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (33617) 16777216, degreeTerms% "05797 1;0579\
    9 -1;18197 -1;18368 -1;19183 -1;19326 -1;22311 -1;22472 -1;23055 -1;23156 -1;25725 -1;2573\
    5 -1;26367 -2;26419 -2;27235 -1;27286 -1;27675 -1;27717 -1;28016 -1;28065 -1;28835 -1;2891\
    3 -1;29563 -1;29654 -1;29854 -1;29900 -1;30139 -2;30230 -2;30262 -1;30298 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05799 P001.0434;18197 P001.0423;18368 P001.0371;19183 P001.0401;19326 P001.0372;22311 P001.041\
    6;22472 P001.0373;23055 P001.0402;23156 P001.0374;25725 P001.0424;25735 P001.0430;26367 P001.0\
    405;26419 P001.0380;26367 P001.0418;26419 P001.0431;27235 P001.0406;27286 P001.0382;27675 P001\
    .0425;27717 P001.0387;28016 P001.0409;28065 P001.0388;28835 P001.0420;28913 P001.0389;29563 P0\
    01.0410;29654 P001.0390;29854 P001.0426;29900 P001.0395;30139 P001.0413;30230 P001.0396;30139 \
    P001.0422;30230 P001.0397;30262 P001.0414;30298 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05797 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (33617) 16777216, degreeTerms% "05797 1;0579\
    9 -1;18197 -1;18368 -1;22311 -1;22472 -1;19183 -1;19326 -1;23055 -1;23156 -1;25725 -1;2573\
    5 -1;26367 -2;26419 -2;27235 -1;27286 -1;27675 -1;27717 -1;28835 -1;28913 -1;28016 -1;2806\
    5 -1;29563 -1;29654 -1;29854 -1;29900 -1;30139 -2;30230 -2;30262 -1;30298 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05799 P001.0434;18197 P001.0423;18368 P001.0371;19183 P001.0401;19326 P001.0372;22311 P001.041\
    6;22472 P001.0373;23055 P001.0402;23156 P001.0374;25725 P001.0424;25735 P001.0430;26367 P001.0\
    405;26419 P001.0380;26367 P001.0418;26419 P001.0431;27235 P001.0406;27286 P001.0382;27675 P001\
    .0425;27717 P001.0387;28016 P001.0409;28065 P001.0388;28835 P001.0420;28913 P001.0389;29563 P0\
    01.0410;29654 P001.0390;29854 P001.0426;29900 P001.0395;30139 P001.0413;30230 P001.0396;30139 \
    P001.0422;30230 P001.0397;30262 P001.0414;30298 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05797 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-35635) 16777216, degreeTerms% "05797 1;05798 -\
    1;24536 -1;24620 -1;24971 -2;25046 -2;27361 -1;27388 -1;27675 -2;27717 -2;28016 -2;28065 -2;28\
    835 -2;28913 -2;29563 -2;29654 -2;29854 -1;29900 -1;30139 -2;30230 -2;30262 -1;30298 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05798 P000.0049;24536 P001.0429;24620 P001.0383;24971 P001.0407;25046 P001.0384;24971 P001.041\
    9;25046 P001.0385;27361 P001.0408;27388 P001.0386;27675 P001.0425;27717 P001.0387;28016 P001.0\
    409;28065 P001.0388;28835 P001.0420;28913 P001.0389;29563 P001.0410;29654 P001.0390;27675 P001\
    .0428;27717 P001.0432;28835 P001.0411;28913 P001.0392;28016 P001.0421;28065 P001.0433;29563 P0\
    01.0412;29654 P001.0394;29854 P001.0426;29900 P001.0395;30139 P001.0413;30230 P001.0396;30139 \
    P001.0422;30230 P001.0397;30262 P001.0414;30298 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06224
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06240


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03049 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1153045) 67108864, degreeTerms% "03049 1;03054 \
    -1;05808 -1;08034 -1;08040 -1;10890 -1;10191 -1;11440 -1;13330 -1;14260 -1;10196 -1;13337 -1;1\
    1447 -1;14274 -1;14643 -1;15082 -1;15101 -1;15411 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03054 P000.0048;05808 P000.0049;08034 P000.0050;08040 P000.0051;10890 P000.0052;10191 P000.005\
    3;11440 P000.0054;13330 P000.0055;14260 P000.0056;10196 P000.0057;13337 P000.0058;11447 P000.0\
    059;14274 P000.0060;14643 P000.0061;15082 P000.0062;15101 P000.0082;15411 R003.1124"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03049 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-59611) 67108864, degreeTerms% "03049 1;0305\
    3 -1;06471 -1;08034 -1;10230 -1;10890 -1;10493 -1;11440 -1;13680 -1;14260 -1;12604 -1;1333\
    7 -1;13706 -1;14274 -1;14792 -1;15082 -1;15249 -1;15411 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03053 P000.0048;06471 P000.0065;08034 P000.0050;10230 P000.0093;10890 P000.0052;10493 P000.006\
    7;11440 P000.0054;13680 P000.0088;14260 P000.0056;12604 P000.0089;13337 P000.0058;13706 P000.0\
    094;14274 P000.0060;14792 P000.0090;15082 P000.0062;15249 R003.1125;15411 R003.1124"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03049 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-326255) 33554432, degreeTerms% "03049 1;03052 -\
    1;06506 -1;08040 -1;10230 -1;10890 -1;12707 -1;13330 -1;13680 -1;14260 -1;10521 -1;11447 -1;13\
    706 -1;14274 -1;14849 -1;15101 -1;15249 -1;15411 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03052 P000.0048;06506 P000.0073;08040 P000.0051;10230 P000.0093;10890 P000.0052;12707 P000.009\
    5;13330 P000.0055;13680 P000.0088;14260 P000.0056;10521 P000.0075;11447 P000.0059;13706 P000.0\
    094;14274 P000.0060;14849 P000.0096;15101 P000.0082;15249 R003.1125;15411 R003.1124"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03049 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2766973) 67108864, degreeTerms% "03049 1;03051 \
    -1;08899 -1;10191 -1;10493 -1;11440 -1;12707 -1;13330 -1;13680 -1;14260 -1;13563 -1;14643 -1;1\
    4792 -1;15082 -1;14849 -1;15101 -1;15249 -1;15411 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03051 P000.0048;08899 P000.0077;10191 P000.0053;10493 P000.0067;11440 P000.0054;12707 P000.009\
    5;13330 P000.0055;13680 P000.0088;14260 P000.0056;13563 P000.0086;14643 P000.0061;14792 P000.0\
    090;15082 P000.0062;14849 P000.0096;15101 P000.0082;15249 R003.1125;15411 R003.1124"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03049 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-123261) 8388608, degreeTerms% "03049 1;0305\
    0 -1;08752 -1;10196 -1;12604 -1;13337 -1;10521 -1;11447 -1;13706 -1;14274 -1;13563 -1;1464\
    3 -1;14792 -1;15082 -1;14849 -1;15101 -1;15249 -1;15411 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03050 P000.0048;08752 P000.0079;10196 P000.0057;12604 P000.0089;13337 P000.0058;10521 P000.007\
    5;11447 P000.0059;13706 P000.0094;14274 P000.0060;13563 P000.0086;14643 P000.0061;14792 P000.0\
    090;15082 P000.0062;14849 P000.0096;15101 P000.0082;15249 R003.1125;15411 R003.1124"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05802 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-552095) 67108864, degreeTerms% "05802 1;05808 -\
    1;16395 -1;17230 -1;17231 -1;18822 -1;18369 -1;19328 -1;22473 -1;23158 -1;18370 -1;22474 -1;19\
    329 -1;23160 -1;25736 -1;26420 -1;26423 -1;27287 -1;24621 -1;25048 -1;25049 -1;27390 -1;27718 \
    -1;28066 -1;28914 -1;29655 -1;27721 -1;28915 -1;28069 -1;29656 -1;29901 -1;30231 -1;30232 -1;3\
    0299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05808 P000.0049;16395 P001.0367;17230 P001.0368;17231 P001.0369;18822 P001.0370;18369 P001.037\
    1;19328 P001.0372;22473 P001.0373;23158 P001.0374;18370 P001.0375;22474 P001.0376;19329 P001.0\
    377;23160 P001.0378;25736 P001.0379;26420 P001.0380;26423 P001.0431;27287 P001.0382;24621 P001\
    .0383;25048 P001.0384;25049 P001.0385;27390 P001.0386;27718 P001.0387;28066 P001.0388;28914 P0\
    01.0389;29655 P001.0390;27721 P001.0432;28915 P001.0392;28069 P001.0433;29656 P001.0394;29901 \
    P001.0395;30231 P001.0396;30232 P001.0397;30299 P001.0398"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05802 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (675405) 67108864, degreeTerms% "05802 1;0580\
    7 -1;17005 -1;17230 -1;18702 -1;18822 -1;19185 -1;19328 -1;23057 -1;23158 -1;22313 -1;2247\
    4 -1;23059 -1;23160 -1;26368 -1;26420 -1;27236 -1;27287 -1;24973 -1;25048 -1;27363 -1;2739\
    0 -1;28017 -1;28066 -1;29564 -1;29655 -1;28837 -1;28915 -1;29565 -1;29656 -1;30140 -1;3023\
    1 -1;30263 -1;30299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05807 P000.0049;17005 P001.0399;17230 P001.0368;18702 P001.0400;18822 P001.0370;19185 P001.040\
    1;19328 P001.0372;23057 P001.0402;23158 P001.0374;22313 P001.0403;22474 P001.0376;23059 P001.0\
    404;23160 P001.0378;26368 P001.0405;26420 P001.0380;27236 P001.0406;27287 P001.0382;24973 P001\
    .0407;25048 P001.0384;27363 P001.0408;27390 P001.0386;28017 P001.0409;28066 P001.0388;29564 P0\
    01.0410;29655 P001.0390;28837 P001.0411;28915 P001.0392;29565 P001.0412;29656 P001.0394;30140 \
    P001.0413;30231 P001.0396;30263 P001.0414;30299 P001.0398"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05802 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-616847) 67108864, degreeTerms% "05802 1;05806 -\
    1;17007 -1;17231 -1;18702 -1;18822 -1;22312 -1;22473 -1;23057 -1;23158 -1;19186 -1;19329 -1;23\
    059 -1;23160 -1;26371 -1;26423 -1;27236 -1;27287 -1;24974 -1;25049 -1;27363 -1;27390 -1;28836 \
    -1;28914 -1;29564 -1;29655 -1;28020 -1;28069 -1;29565 -1;29656 -1;30141 -1;30232 -1;30263 -1;3\
    0299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05806 P000.0049;17007 P001.0415;17231 P001.0369;18702 P001.0400;18822 P001.0370;22312 P001.041\
    6;22473 P001.0373;23057 P001.0402;23158 P001.0374;19186 P001.0417;19329 P001.0377;23059 P001.0\
    404;23160 P001.0378;26371 P001.0418;26423 P001.0431;27236 P001.0406;27287 P001.0382;24974 P001\
    .0419;25049 P001.0385;27363 P001.0408;27390 P001.0386;28836 P001.0420;28914 P001.0389;29564 P0\
    01.0410;29655 P001.0390;28020 P001.0421;28069 P001.0433;29565 P001.0412;29656 P001.0394;30141 \
    P001.0422;30232 P001.0397;30263 P001.0414;30299 P001.0398"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05802 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-106421) 67108864, degreeTerms% "05802 1;05805 -\
    1;18198 -1;18369 -1;19185 -1;19328 -1;22312 -1;22473 -1;23057 -1;23158 -1;25721 -1;25736 -1;26\
    368 -1;26420 -1;26371 -1;26423 -1;27236 -1;27287 -1;27676 -1;27718 -1;28017 -1;28066 -1;28836 \
    -1;28914 -1;29564 -1;29655 -1;29855 -1;29901 -1;30140 -1;30231 -1;30141 -1;30232 -1;30263 -1;3\
    0299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05805 P000.0049;18198 P001.0423;18369 P001.0371;19185 P001.0401;19328 P001.0372;22312 P001.041\
    6;22473 P001.0373;23057 P001.0402;23158 P001.0374;25721 P001.0440;25736 P001.0379;26368 P001.0\
    405;26420 P001.0380;26371 P001.0418;26423 P001.0431;27236 P001.0406;27287 P001.0382;27676 P001\
    .0425;27718 P001.0387;28017 P001.0409;28066 P001.0388;28836 P001.0420;28914 P001.0389;29564 P0\
    01.0410;29655 P001.0390;29855 P001.0426;29901 P001.0395;30140 P001.0413;30231 P001.0396;30141 \
    P001.0422;30232 P001.0397;30263 P001.0414;30299 P001.0398"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05802 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (201885) 33554432, degreeTerms% "05802 1;0580\
    4 -1;18192 -1;18370 -1;22313 -1;22474 -1;19186 -1;19329 -1;23059 -1;23160 -1;25721 -1;2573\
    6 -1;26368 -1;26420 -1;26371 -1;26423 -1;27236 -1;27287 -1;27679 -1;27721 -1;28837 -1;2891\
    5 -1;28020 -1;28069 -1;29565 -1;29656 -1;29855 -1;29901 -1;30140 -1;30231 -1;30141 -1;3023\
    2 -1;30263 -1;30299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05804 P000.0049;18192 P001.0427;18370 P001.0375;22313 P001.0403;22474 P001.0376;19186 P001.041\
    7;19329 P001.0377;23059 P001.0404;23160 P001.0378;25721 P001.0440;25736 P001.0379;26368 P001.0\
    405;26420 P001.0380;26371 P001.0418;26423 P001.0431;27236 P001.0406;27287 P001.0382;27679 P001\
    .0428;27721 P001.0432;28837 P001.0411;28915 P001.0392;28020 P001.0421;28069 P001.0433;29565 P0\
    01.0412;29656 P001.0394;29855 P001.0426;29901 P001.0395;30140 P001.0413;30231 P001.0396;30141 \
    P001.0422;30232 P001.0397;30263 P001.0414;30299 P001.0398"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05802 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-246107) 16777216, degreeTerms% "05802 1;05\
    803 -1;24537 -1;24621 -1;24973 -1;25048 -1;24974 -1;25049 -1;27363 -1;27390 -1;27676 -1;27\
    718 -1;28017 -1;28066 -1;28836 -1;28914 -1;29564 -1;29655 -1;27679 -1;27721 -1;28837 -1;28\
    915 -1;28020 -1;28069 -1;29565 -1;29656 -1;29855 -1;29901 -1;30140 -1;30231 -1;30141 -1;30\
    232 -1;30263 -1;30299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05803 P000.0049;24537 P001.0429;24621 P001.0383;24973 P001.0407;25048 P001.0384;24974 P001.041\
    9;25049 P001.0385;27363 P001.0408;27390 P001.0386;27676 P001.0425;27718 P001.0387;28017 P001.0\
    409;28066 P001.0388;28836 P001.0420;28914 P001.0389;29564 P001.0410;29655 P001.0390;27679 P001\
    .0428;27721 P001.0432;28837 P001.0411;28915 P001.0392;28020 P001.0421;28069 P001.0433;29565 P0\
    01.0412;29656 P001.0394;29855 P001.0426;29901 P001.0395;30140 P001.0413;30231 P001.0396;30141 \
    P001.0422;30232 P001.0397;30263 P001.0414;30299 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03070 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-391089) 67108864, degreeTerms% "03070 1;03075 \
    -1;05815 -1;08047 -1;08066 -1;10923 -1;10210 -1;11460 -1;13349 -1;14287 -1;10184 -1;13369 -1;1\
    1474 -1;14320 -1;14638 -1;15108 -1;15125 -1;15417 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03075 P000.0048;05815 P000.0049;08047 P000.0050;08066 P000.0051;10923 P000.0052;10210 P000.005\
    3;11460 P000.0054;13349 P000.0055;14287 P000.0056;10184 P000.0083;13369 P000.0058;11474 P000.0\
    059;14320 P000.0060;14638 P000.0085;15108 P000.0062;15125 P000.0082;15417 R003.1124"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03070 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-194211) 33554432, degreeTerms% "03070 1;03074 \
    -1;06513 -1;08047 -1;10251 -1;10923 -1;10584 -1;11460 -1;13774 -1;14287 -1;12590 -1;13369 -1;1\
    3807 -1;14320 -1;14785 -1;15108 -1;15255 -1;15417 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03074 P000.0048;06513 P000.0065;08047 P000.0050;10251 P000.0093;10923 P000.0052;10584 P000.006\
    7;11460 P000.0054;13774 P000.0088;14287 P000.0056;12590 P000.0089;13369 P000.0058;13807 P000.0\
    094;14320 P000.0060;14785 P000.0090;15108 P000.0062;15255 R003.1125;15417 R003.1124"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03070 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-519547) 67108864, degreeTerms% "03070 1;03073 \
    -1;06653 -1;08066 -1;10251 -1;10923 -1;12741 -1;13349 -1;13774 -1;14287 -1;10710 -1;11474 -1;1\
    3807 -1;14320 -1;14874 -1;15125 -1;15255 -1;15417 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03073 P000.0048;06653 P000.0073;08066 P000.0051;10251 P000.0093;10923 P000.0052;12741 P000.007\
    4;13349 P000.0055;13774 P000.0088;14287 P000.0056;10710 P000.0075;11474 P000.0059;13807 P000.0\
    094;14320 P000.0060;14874 P000.0096;15125 P000.0082;15255 R003.1125;15417 R003.1124"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03070 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-144841) 33554432, degreeTerms% "03070 1;03072 \
    -1;08906 -1;10210 -1;10584 -1;11460 -1;12741 -1;13349 -1;13774 -1;14287 -1;13523 -1;14638 -1;1\
    4785 -1;15108 -1;14874 -1;15125 -1;15255 -1;15417 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03072 P000.0048;08906 P000.0077;10210 P000.0053;10584 P000.0067;11460 P000.0054;12741 P000.007\
    4;13349 P000.0055;13774 P000.0088;14287 P000.0056;13523 P000.0086;14638 P000.0085;14785 P000.0\
    090;15108 P000.0062;14874 P000.0096;15125 P000.0082;15255 R003.1125;15417 R003.1124"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03070 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-197929) 67108864, degreeTerms% "03070 1;03071 \
    -1;08717 -1;10184 -1;12590 -1;13369 -1;10710 -1;11474 -1;13807 -1;14320 -1;13523 -1;14638 -1;1\
    4785 -1;15108 -1;14874 -1;15125 -1;15255 -1;15417 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03071 P000.0048;08717 P000.0079;10184 P000.0083;12590 P000.0089;13369 P000.0058;10710 P000.007\
    5;11474 P000.0059;13807 P000.0094;14320 P000.0060;13523 P000.0086;14638 P000.0085;14785 P000.0\
    090;15108 P000.0062;14874 P000.0096;15125 P000.0082;15255 R003.1125;15417 R003.1124"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06240
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06256


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05809 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-637513) 67108864, degreeTerms% "05809 1;05815 -\
    1;16396 -1;17232 -1;17235 -1;18827 -1;18372 -1;19331 -1;22476 -1;23162 -1;18368 -1;22479 -1;19\
    333 -1;23167 -1;25735 -1;26424 -1;26427 -1;27288 -1;24623 -1;25051 -1;25053 -1;27392 -1;27722 \
    -1;28070 -1;28916 -1;29657 -1;27725 -1;28918 -1;28073 -1;29659 -1;29902 -1;30233 -1;30235 -1;3\
    0300 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05815 P000.0049;16396 P001.0367;17232 P001.0368;17235 P001.0369;18827 P001.0370;18372 P001.037\
    1;19331 P001.0372;22476 P001.0373;23162 P001.0374;18368 P001.0435;22479 P001.0376;19333 P001.0\
    377;23167 P001.0378;25735 P001.0439;26424 P001.0380;26427 P001.0431;27288 P001.0382;24623 P001\
    .0383;25051 P001.0384;25053 P001.0385;27392 P001.0386;27722 P001.0387;28070 P001.0388;28916 P0\
    01.0389;29657 P001.0390;27725 P001.0432;28918 P001.0392;28073 P001.0433;29659 P001.0394;29902 \
    P001.0395;30233 P001.0396;30235 P001.0397;30300 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05809 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (174063) 16777216, degreeTerms% "05809 1;0581\
    4 -1;17008 -1;17232 -1;18707 -1;18827 -1;19192 -1;19331 -1;23066 -1;23162 -1;22320 -1;2247\
    9 -1;23073 -1;23167 -1;26372 -1;26424 -1;27237 -1;27288 -1;24980 -1;25051 -1;27370 -1;2739\
    2 -1;28021 -1;28070 -1;29566 -1;29657 -1;28840 -1;28918 -1;29568 -1;29659 -1;30142 -1;3023\
    3 -1;30264 -1;30300 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05814 P000.0049;17008 P001.0399;17232 P001.0368;18707 P001.0400;18827 P001.0370;19192 P001.040\
    1;19331 P001.0372;23066 P001.0402;23162 P001.0374;22320 P001.0403;22479 P001.0376;23073 P001.0\
    404;23167 P001.0378;26372 P001.0405;26424 P001.0380;27237 P001.0406;27288 P001.0382;24980 P001\
    .0407;25051 P001.0384;27370 P001.0408;27392 P001.0386;28021 P001.0409;28070 P001.0388;29566 P0\
    01.0410;29657 P001.0390;28840 P001.0411;28918 P001.0392;29568 P001.0412;29659 P001.0394;30142 \
    P001.0413;30233 P001.0396;30264 P001.0414;30300 P001.0398"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05809 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (424255) 67108864, degreeTerms% "05809 1;0581\
    3 -1;17013 -1;17235 -1;18707 -1;18827 -1;22316 -1;22476 -1;23066 -1;23162 -1;19195 -1;1933\
    3 -1;23073 -1;23167 -1;26381 -1;26427 -1;27237 -1;27288 -1;24983 -1;25053 -1;27370 -1;2739\
    2 -1;28838 -1;28916 -1;29566 -1;29657 -1;28030 -1;28073 -1;29568 -1;29659 -1;30144 -1;3023\
    5 -1;30264 -1;30300 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05813 P000.0049;17013 P001.0415;17235 P001.0369;18707 P001.0400;18827 P001.0370;22316 P001.041\
    6;22476 P001.0373;23066 P001.0402;23162 P001.0374;19195 P001.0417;19333 P001.0377;23073 P001.0\
    404;23167 P001.0378;26381 P001.0418;26427 P001.0431;27237 P001.0406;27288 P001.0382;24983 P001\
    .0419;25053 P001.0385;27370 P001.0408;27392 P001.0386;28838 P001.0420;28916 P001.0389;29566 P0\
    01.0410;29657 P001.0390;28030 P001.0421;28073 P001.0433;29568 P001.0412;29659 P001.0394;30144 \
    P001.0422;30235 P001.0397;30264 P001.0414;30300 P001.0398"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05809 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2019497) 67108864, degreeTerms% "05809 1;05\
    812 -1;18199 -1;18372 -1;19192 -1;19331 -1;22316 -1;22476 -1;23066 -1;23162 -1;25717 -1;25\
    735 -1;26372 -1;26424 -1;26381 -1;26427 -1;27237 -1;27288 -1;27680 -1;27722 -1;28021 -1;28\
    070 -1;28838 -1;28916 -1;29566 -1;29657 -1;29856 -1;29902 -1;30142 -1;30233 -1;30144 -1;30\
    235 -1;30264 -1;30300 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05812 P000.0049;18199 P001.0423;18372 P001.0371;19192 P001.0401;19331 P001.0372;22316 P001.041\
    6;22476 P001.0373;23066 P001.0402;23162 P001.0374;25717 P001.0440;25735 P001.0439;26372 P001.0\
    405;26424 P001.0380;26381 P001.0418;26427 P001.0431;27237 P001.0406;27288 P001.0382;27680 P001\
    .0425;27722 P001.0387;28021 P001.0409;28070 P001.0388;28838 P001.0420;28916 P001.0389;29566 P0\
    01.0410;29657 P001.0390;29856 P001.0426;29902 P001.0395;30142 P001.0413;30233 P001.0396;30144 \
    P001.0422;30235 P001.0397;30264 P001.0414;30300 P001.0398"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05809 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1202375) 67108864, degreeTerms% "05809 1;05\
    811 -1;18190 -1;18368 -1;22320 -1;22479 -1;19195 -1;19333 -1;23073 -1;23167 -1;25717 -1;25\
    735 -1;26372 -1;26424 -1;26381 -1;26427 -1;27237 -1;27288 -1;27689 -1;27725 -1;28840 -1;28\
    918 -1;28030 -1;28073 -1;29568 -1;29659 -1;29856 -1;29902 -1;30142 -1;30233 -1;30144 -1;30\
    235 -1;30264 -1;30300 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05811 P000.0049;18190 P001.0427;18368 P001.0435;22320 P001.0403;22479 P001.0376;19195 P001.041\
    7;19333 P001.0377;23073 P001.0404;23167 P001.0378;25717 P001.0440;25735 P001.0439;26372 P001.0\
    405;26424 P001.0380;26381 P001.0418;26427 P001.0431;27237 P001.0406;27288 P001.0382;27689 P001\
    .0428;27725 P001.0432;28840 P001.0411;28918 P001.0392;28030 P001.0421;28073 P001.0433;29568 P0\
    01.0412;29659 P001.0394;29856 P001.0426;29902 P001.0395;30142 P001.0413;30233 P001.0396;30144 \
    P001.0422;30235 P001.0397;30264 P001.0414;30300 P001.0398"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05809 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-103477) 67108864, degreeTerms% "05809 1;05810 -\
    1;24539 -1;24623 -1;24980 -1;25051 -1;24983 -1;25053 -1;27370 -1;27392 -1;27680 -1;27722 -1;28\
    021 -1;28070 -1;28838 -1;28916 -1;29566 -1;29657 -1;27689 -1;27725 -1;28840 -1;28918 -1;28030 \
    -1;28073 -1;29568 -1;29659 -1;29856 -1;29902 -1;30142 -1;30233 -1;30144 -1;30235 -1;30264 -1;3\
    0300 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05810 P000.0049;24539 P001.0429;24623 P001.0383;24980 P001.0407;25051 P001.0384;24983 P001.041\
    9;25053 P001.0385;27370 P001.0408;27392 P001.0386;27680 P001.0425;27722 P001.0387;28021 P001.0\
    409;28070 P001.0388;28838 P001.0420;28916 P001.0389;29566 P001.0410;29657 P001.0390;27689 P001\
    .0428;27725 P001.0432;28840 P001.0411;28918 P001.0392;28030 P001.0421;28073 P001.0433;29568 P0\
    01.0412;29659 P001.0394;29856 P001.0426;29902 P001.0395;30142 P001.0413;30233 P001.0396;30144 \
    P001.0422;30235 P001.0397;30264 P001.0414;30300 P001.0398"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03085 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1555015) 33554432, degreeTerms% "03085 1;03088 \
    -1;05820 -1;08060 -2;10928 -1;10203 -2;11467 -2;13356 -2;14300 -2;14648 -1;15120 -2;15421 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03088 P000.0080;05820 P000.0049;08060 P000.0050;08060 P000.0051;10928 P000.0052;10203 P000.009\
    1;11467 P000.0054;13356 P000.0055;14300 P000.0056;10203 P000.0083;13356 P000.0058;11467 P000.0\
    059;14300 P000.0060;14648 P000.0092;15120 P000.0062;15120 P000.0082;15421 R003.1124"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03085 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1396369) 67108864, degreeTerms% "03085 1;03087 \
    -1;06548 -1;08060 -1;10262 -1;10928 -1;10612 -1;11467 -1;13786 -2;14300 -2;12643 -1;13356 -1;1\
    4817 -1;15120 -1;15259 -1;15421 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03087 P000.0080;06548 P000.0065;08060 P000.0050;10262 P000.0097;10928 P000.0052;10612 P000.006\
    7;11467 P000.0054;13786 P000.0088;14300 P000.0056;12643 P000.0089;13356 P000.0058;13786 P000.0\
    094;14300 P000.0060;14817 P000.0090;15120 P000.0062;15259 R003.1125;15421 R003.1124"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03085 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1396369) 67108864, degreeTerms% "03085 1;03087 \
    -1;06548 -1;08060 -1;10262 -1;10928 -1;12643 -1;13356 -1;13786 -2;14300 -2;10612 -1;11467 -1;1\
    4817 -1;15120 -1;15259 -1;15421 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03087 P000.0080;06548 P000.0065;08060 P000.0050;10262 P000.0097;10928 P000.0052;10612 P000.006\
    7;11467 P000.0054;13786 P000.0088;14300 P000.0056;12643 P000.0089;13356 P000.0058;13786 P000.0\
    094;14300 P000.0060;14817 P000.0090;15120 P000.0062;15259 R003.1125;15421 R003.1124"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03085 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-470527) 33554432, degreeTerms% "03085 1;03086 -\
    1;08759 -1;10203 -1;10612 -1;11467 -1;12643 -1;13356 -1;13786 -1;14300 -1;13536 -1;14648 -1;14\
    817 -2;15120 -2;15259 -1;15421 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03086 P000.0080;08759 P000.0077;10203 P000.0091;10612 P000.0067;11467 P000.0054;12643 P000.009\
    5;13356 P000.0055;13786 P000.0088;14300 P000.0056;13536 P000.0078;14648 P000.0092;14817 P000.0\
    090;15120 P000.0062;14817 P000.0096;15120 P000.0082;15259 R003.1125;15421 R003.1124"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03085 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-470527) 33554432, degreeTerms% "03085 1;03086 \
    -1;08759 -1;10203 -1;12643 -1;13356 -1;10612 -1;11467 -1;13786 -1;14300 -1;13536 -1;14648 -1;1\
    4817 -2;15120 -2;15259 -1;15421 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03086 P000.0080;08759 P000.0077;10203 P000.0091;10612 P000.0067;11467 P000.0054;12643 P000.009\
    5;13356 P000.0055;13786 P000.0088;14300 P000.0056;13536 P000.0078;14648 P000.0092;14817 P000.0\
    090;15120 P000.0062;14817 P000.0096;15120 P000.0082;15259 R003.1125;15421 R003.1124"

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
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05816 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (60245) 33554432, degreeTerms% "05816 1;0582\
    0 -1;16397 -1;17234 -2;18828 -1;18371 -2;19332 -2;22477 -2;23164 -2;25737 -1;26426 -2;2728\
    9 -1;24624 -1;25052 -2;27393 -1;27724 -2;28072 -2;28917 -2;29658 -2;29903 -1;30234 -2;3030\
    1 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05820 P000.0049;16397 P001.0367;17234 P001.0368;17234 P001.0369;18828 P001.0370;18371 R003.112\
    0;19332 P001.0372;22477 P001.0373;23164 P001.0374;18371 P001.0435;22477 P001.0376;19332 P001.0\
    377;23164 P001.0378;25737 R003.1121;26426 P001.0380;26426 P001.0431;27289 P001.0382;24624 P001\
    .0383;25052 P001.0384;25052 P001.0385;27393 P001.0386;27724 P001.0387;28072 P001.0388;28917 P0\
    01.0389;29658 P001.0390;27724 P001.0432;28917 P001.0392;28072 P001.0433;29658 P001.0394;29903 \
    P001.0395;30234 P001.0396;30234 P001.0397;30301 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05816 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (606145) 67108864, degreeTerms% "05816 1;05819 -\
    1;17010 -1;17234 -1;18708 -1;18828 -1;19193 -1;19332 -1;23068 -2;23164 -2;22317 -1;22477 -1;26\
    375 -1;26426 -1;27238 -1;27289 -1;24981 -1;25052 -1;27371 -1;27393 -1;28024 -1;28072 -1;29567 \
    -2;29658 -2;28839 -1;28917 -1;30143 -1;30234 -1;30265 -1;30301 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05819 P001.0434;17010 P001.0399;17234 P001.0368;18708 P001.0400;18828 P001.0370;19193 P001.040\
    1;19332 P001.0372;23068 P001.0402;23164 P001.0374;22317 P001.0403;22477 P001.0376;23068 P001.0\
    404;23164 P001.0378;26375 P001.0405;26426 P001.0380;27238 P001.0406;27289 P001.0382;24981 P001\
    .0407;25052 P001.0384;27371 P001.0408;27393 P001.0386;28024 P001.0409;28072 P001.0388;29567 P0\
    01.0410;29658 P001.0390;28839 P001.0411;28917 P001.0392;29567 P001.0412;29658 P001.0394;30143 \
    P001.0413;30234 P001.0396;30265 P001.0414;30301 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05816 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (606145) 67108864, degreeTerms% "05816 1;05819 -\
    1;17010 -1;17234 -1;18708 -1;18828 -1;22317 -1;22477 -1;23068 -2;23164 -2;19193 -1;19332 -1;26\
    375 -1;26426 -1;27238 -1;27289 -1;24981 -1;25052 -1;27371 -1;27393 -1;28839 -1;28917 -1;29567 \
    -2;29658 -2;28024 -1;28072 -1;30143 -1;30234 -1;30265 -1;30301 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05819 P001.0434;17010 P001.0399;17234 P001.0368;18708 P001.0400;18828 P001.0370;19193 P001.040\
    1;19332 P001.0372;23068 P001.0402;23164 P001.0374;22317 P001.0403;22477 P001.0376;23068 P001.0\
    404;23164 P001.0378;26375 P001.0405;26426 P001.0380;27238 P001.0406;27289 P001.0382;24981 P001\
    .0407;25052 P001.0384;27371 P001.0408;27393 P001.0386;28024 P001.0409;28072 P001.0388;29567 P0\
    01.0410;29658 P001.0390;28839 P001.0411;28917 P001.0392;29567 P001.0412;29658 P001.0394;30143 \
    P001.0413;30234 P001.0396;30265 P001.0414;30301 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05816 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (16943) 4194304, degreeTerms% "05816 1;0581\
    8 -1;18193 -1;18371 -1;19193 -1;19332 -1;22317 -1;22477 -1;23068 -1;23164 -1;25719 -1;2573\
    7 -1;26375 -2;26426 -2;27238 -1;27289 -1;27683 -1;27724 -1;28024 -1;28072 -1;28839 -1;2891\
    7 -1;29567 -1;29658 -1;29857 -1;29903 -1;30143 -2;30234 -2;30265 -1;30301 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05818 P001.0434;18193 P001.0423;18371 R003.1120;19193 P001.0401;19332 P001.0372;22317 P001.041\
    6;22477 P001.0373;23068 P001.0402;23164 P001.0374;25719 P001.0424;25737 R003.1121;26375 P001.0\
    405;26426 P001.0380;26375 P001.0418;26426 P001.0431;27238 P001.0406;27289 P001.0382;27683 P001\
    .0425;27724 P001.0387;28024 P001.0409;28072 P001.0388;28839 P001.0420;28917 P001.0389;29567 P0\
    01.0410;29658 P001.0390;29857 P001.0426;29903 P001.0395;30143 P001.0413;30234 P001.0396;30143 \
    P001.0422;30234 P001.0397;30265 P001.0414;30301 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05816 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (16943) 4194304, degreeTerms% "05816 1;0581\
    8 -1;18193 -1;18371 -1;22317 -1;22477 -1;19193 -1;19332 -1;23068 -1;23164 -1;25719 -1;2573\
    7 -1;26375 -2;26426 -2;27238 -1;27289 -1;27683 -1;27724 -1;28839 -1;28917 -1;28024 -1;2807\
    2 -1;29567 -1;29658 -1;29857 -1;29903 -1;30143 -2;30234 -2;30265 -1;30301 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05818 P001.0434;18193 P001.0423;18371 R003.1120;19193 P001.0401;19332 P001.0372;22317 P001.041\
    6;22477 P001.0373;23068 P001.0402;23164 P001.0374;25719 P001.0424;25737 R003.1121;26375 P001.0\
    405;26426 P001.0380;26375 P001.0418;26426 P001.0431;27238 P001.0406;27289 P001.0382;27683 P001\
    .0425;27724 P001.0387;28024 P001.0409;28072 P001.0388;28839 P001.0420;28917 P001.0389;29567 P0\
    01.0410;29658 P001.0390;29857 P001.0426;29903 P001.0395;30143 P001.0413;30234 P001.0396;30143 \
    P001.0422;30234 P001.0397;30265 P001.0414;30301 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06256
end
end

/- ENReplay.Batches.Degree.B0098 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06272


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05816 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-388643) 67108864, degreeTerms% "05816 1;05817 -\
    1;24540 -1;24624 -1;24981 -2;25052 -2;27371 -1;27393 -1;27683 -2;27724 -2;28024 -2;28072 -2;28\
    839 -2;28917 -2;29567 -2;29658 -2;29857 -1;29903 -1;30143 -2;30234 -2;30265 -1;30301 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05817 P000.0049;24540 P001.0429;24624 P001.0383;24981 P001.0407;25052 P001.0384;24981 P001.041\
    9;25052 P001.0385;27371 P001.0408;27393 P001.0386;27683 P001.0425;27724 P001.0387;28024 P001.0\
    409;28072 P001.0388;28839 P001.0420;28917 P001.0389;29567 P001.0410;29658 P001.0390;27683 P001\
    .0428;27724 P001.0432;28839 P001.0411;28917 P001.0392;28024 P001.0421;28072 P001.0433;29567 P0\
    01.0412;29658 P001.0394;29857 P001.0426;29903 P001.0395;30143 P001.0413;30234 P001.0396;30143 \
    P001.0422;30234 P001.0397;30265 P001.0414;30301 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00580 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1131327) 67108864, degreeTerms% "00580 1;00583 \
    -1;02045 -1;03108 -1;02797 -1;03529 -1;03026 -1;03607 -1;03342 -1;03706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00583 P001.0478;02045 P002.0780;02797 P002.0817;03026 P002.0770;03342 P002.0771;03108 P002.078\
    1;03529 P002.0813;03607 P002.0774;03706 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00580 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-471325) 33554432, degreeTerms% "00580 1;00581 -\
    1;02256 -1;03108 -1;02936 -1;03529 -1;03062 -1;03607 -1;03468 -1;03706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00581 P001.0478;02256 P002.0814;02936 P002.0820;03062 P002.0772;03468 P003.1007;03108 P002.078\
    1;03529 P002.0813;03607 P002.0774;03706 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00580 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1745951) 67108864, degreeTerms% "00580 1;00599 \
    -1;01528 -1;02797 -1;02936 -1;03529 -1;01780 -1;03342 -1;03468 -1;03706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00599 P001.0478;01528 P002.0776;01780 P002.0909;02797 P002.0817;03342 P002.0771;02936 P002.082\
    0;03468 P003.1007;03529 P002.0813;03706 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00580 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-882269) 33554432, degreeTerms% "00580 1;00589 -\
    1;01665 -1;03026 -1;03062 -1;03607 -1;01780 -1;03342 -1;03468 -1;03706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00589 P001.0478;01665 P002.0768;01780 P002.0909;03026 P002.0770;03342 P002.0771;03062 P002.077\
    2;03468 P003.1007;03607 P002.0774;03706 P002.0775"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02242 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-302011) 33554432, degreeTerms% "02242 1;02244 -\
    1;05827 -1;06771 -1;08807 -1;09301 -1;08891 -1;09349 -1;12104 -1;12225 -1;12752 -1;13008 -1;13\
    602 -1;13805 -1;13620 -1;13823 -1;14040 -1;14316 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02244 P003.0966;05827 P003.1006;06771 P003.0971;08807 P003.0985;09301 P003.0972;08891 P003.099\
    2;09349 P003.0973;12104 P003.0986;12225 P003.0974;12752 P003.1003;13008 P003.0979;13602 P003.0\
    989;13805 P003.0980;13620 P003.1011;13823 P003.1009;14040 P003.0990;14316 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02242 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-418125) 67108864, degreeTerms% "02242 1;02256 -\
    1;04633 -1;06771 -1;06616 -1;09301 -1;06651 -1;09349 -1;09077 -1;12225 -1;12436 -1;13008 -1;12\
    711 -1;13805 -1;12736 -1;13823 -1;13444 -1;14316 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02256 P003.0966;04633 P003.0967;06616 P003.0968;06651 P003.0969;09077 P003.0970;06771 P003.097\
    1;09301 P003.0972;09349 P003.0973;12225 P003.0974;12436 P003.0975;12711 P003.0976;12736 P003.1\
    002;13444 P003.0978;13008 P003.0979;13805 P003.0980;13823 P003.1009;14316 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02242 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-657593) 33554432, degreeTerms% "02242 1;02251 -\
    1;05307 -1;08807 -1;06616 -1;09301 -1;07530 -1;12104 -1;09077 -1;12225 -1;09947 -1;13602 -1;12\
    711 -1;13805 -1;11048 -1;14040 -1;13444 -1;14316 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02251 P003.0966;05307 P003.0983;06616 P003.0968;07530 P003.0984;09077 P003.0970;08807 P003.098\
    5;09301 P003.0972;12104 P003.0986;12225 P003.0974;09947 P003.0987;12711 P003.0976;11048 P003.0\
    988;13444 P003.0978;13602 P003.0989;13805 P003.0980;14040 P003.0990;14316 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02242 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-218949) 8388608, degreeTerms% "02242 1;0224\
    7 -1;05405 -1;08891 -1;06651 -1;09349 -1;07530 -1;12104 -1;09077 -1;12225 -1;10010 -1;1362\
    0 -1;12736 -1;13823 -1;11048 -1;14040 -1;13444 -1;14316 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02247 P003.0966;05405 P003.0991;06651 P003.0969;07530 P003.0984;09077 P003.0970;08891 P003.099\
    2;09349 P003.0973;12104 P003.0986;12225 P003.0974;10010 P003.0993;12736 P003.1002;11048 P003.0\
    988;13444 P003.0978;13620 P003.1011;13823 P003.1009;14040 P003.0990;14316 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02242 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1185313) 33554432, degreeTerms% "02242 1;02243 \
    -1;08645 -1;12752 -1;12436 -1;13008 -1;09947 -1;13602 -1;12711 -1;13805 -1;10010 -1;13620 -1;1\
    2736 -1;13823 -1;11048 -1;14040 -1;13444 -1;14316 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02243 P003.0966;08645 P003.0997;12436 P003.0975;09947 P003.0987;12711 P003.0976;10010 P003.099\
    3;12736 P003.1002;11048 P003.0988;13444 P003.0978;12752 P003.1003;13008 P003.0979;13602 P003.0\
    989;13805 P003.0980;13620 P003.1011;13823 P003.1009;14040 P003.0990;14316 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02031 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (661795) 67108864, degreeTerms% "02031 1;02045 -\
    1;04562 -1;06660 -1;06406 -1;09181 -1;06462 -1;09221 -1;08910 -1;12139 -1;12374 -1;12878 -1;12\
    647 -1;13664 -1;12673 -1;13725 -1;13417 -1;14243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02045 P003.0966;04562 P003.0967;06406 P003.0968;06462 P003.0969;08910 P003.0970;06660 P003.097\
    1;09181 P003.0972;09221 P003.0973;12139 P003.0974;12374 P003.0975;12647 P003.0976;12673 P003.0\
    977;13417 P003.0978;12878 P003.0979;13664 P003.0980;13725 P003.0981;14243 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02031 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (219871) 33554432, degreeTerms% "02031 1;02033 -\
    1;05826 -1;06660 -1;08660 -1;09181 -1;08716 -1;09221 -1;12021 -1;12139 -1;12750 -1;12878 -1;13\
    461 -1;13664 -1;13522 -1;13725 -1;13967 -1;14243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02033 P003.0966;05826 P003.0995;06660 P003.0971;08660 P003.0985;09181 P003.0972;08716 P003.099\
    2;09221 P003.0973;12021 R003.1126;12139 P003.0974;12750 P003.0996;12878 P003.0979;13461 P003.0\
    989;13664 P003.0980;13522 P003.0994;13725 P003.0981;13967 P003.0990;14243 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02031 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1195915) 67108864, degreeTerms% "02031 1;0\
    2040 -1;05216 -1;06406 -1;08660 -1;09181 -1;07498 -1;08910 -1;12021 -1;12139 -1;09856 -1;1\
    2647 -1;13461 -1;13664 -1;10996 -1;13417 -1;13967 -1;14243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02040 P003.0966;05216 P003.0983;06406 P003.0968;07498 R003.1127;08910 P003.0970;08660 P003.098\
    5;09181 P003.0972;12021 R003.1126;12139 P003.0974;09856 P003.0987;12647 P003.0976;10996 P003.0\
    988;13417 P003.0978;13461 P003.0989;13664 P003.0980;13967 P003.0990;14243 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02031 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-204747) 67108864, degreeTerms% "02031 1;02036 \
    -1;05370 -1;06462 -1;08716 -1;09221 -1;07498 -1;08910 -1;12021 -1;12139 -1;09982 -1;12673 -1;1\
    3522 -1;13725 -1;10996 -1;13417 -1;13967 -1;14243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02036 P003.0966;05370 P003.0991;06462 P003.0969;07498 R003.1127;08910 P003.0970;08716 P003.099\
    2;09221 P003.0973;12021 R003.1126;12139 P003.0974;09982 P003.0993;12673 P003.0977;10996 P003.0\
    988;13417 P003.0978;13522 P003.0994;13725 P003.0981;13967 P003.0990;14243 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02031 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (5863) 67108864, degreeTerms% "02031 1;02032 -1;\
    08618 -1;12374 -1;12750 -1;12878 -1;09856 -1;12647 -1;13461 -1;13664 -1;09982 -1;12673 -1;1352\
    2 -1;13725 -1;10996 -1;13417 -1;13967 -1;14243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02032 P003.0966;08618 P003.0997;12374 P003.0975;09856 P003.0987;12647 P003.0976;09982 P003.099\
    3;12673 P003.0977;10996 P003.0988;13417 P003.0978;12750 P003.0996;12878 P003.0979;13461 P003.0\
    989;13664 P003.0980;13522 P003.0994;13725 P003.0981;13967 P003.0990;14243 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05821 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-453225) 33554432, degreeTerms% "05821 1;05\
    827 -1;16466 -1;17236 -1;18512 -1;19335 -1;18521 -1;19342 -1;22578 -1;23169 -1;22326 -1;24\
    333 -1;26161 -1;26850 -1;26180 -1;26860 -1;30332 -1;30785 -1;24286 -1;24353 -1;26752 -1;26\
    884 -1;26758 -1;26890 -1;30765 -1;30820 -1;31331 -1;31365 -1;31445 -1;31500 -1;31452 -1;31\
    507 -1;31574 -1;31616 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05827 R003.1128;16466 R003.1129;17236 R003.1130;18512 R003.1131;19335 R003.1132;18521 R003.113\
    3;19342 R003.1134;22578 R003.1135;23169 R003.1136;22326 R003.1137;24333 R003.1138;26161 R003.1\
    139;26850 R003.1140;26180 R003.1141;26860 R003.1142;30332 R003.1143;30785 R003.1144;24286 R003\
    .1145;24353 R003.1146;26752 R003.1147;26884 R003.1148;26758 R003.1149;26890 R003.1150;30765 R0\
    03.1151;30820 R003.1152;31331 R003.1153;31365 R003.1154;31445 R003.1155;31500 R003.1156;31452 \
    R003.1157;31507 R003.1158;31574 R003.1159;31616 R003.1160"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06288


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05821 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1250565) 67108864, degreeTerms% "05821 1;05\
    826 -1;16478 -1;17236 -1;18542 -1;19335 -1;18547 -1;19342 -1;22599 -1;23169 -1;24268 -1;24\
    333 -1;26718 -1;26850 -1;26728 -1;26860 -1;30748 -1;30785 -1;22353 -1;24353 -1;26195 -1;26\
    884 -1;26206 -1;26890 -1;30359 -1;30820 -1;31342 -1;31365 -1;31463 -1;31500 -1;31467 -1;31\
    507 -1;31585 -1;31616 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05826 R003.1128;16478 R003.1161;17236 R003.1130;18542 R003.1162;19335 R003.1132;18547 R003.116\
    3;19342 R003.1134;22599 R003.1164;23169 R003.1136;24268 R003.1165;24333 R003.1138;26718 R003.1\
    166;26850 R003.1140;26728 R003.1167;26860 R003.1142;30748 R003.1168;30785 R003.1144;22353 R003\
    .1169;24353 R003.1146;26195 R003.1170;26884 R003.1148;26206 R003.1171;26890 R003.1150;30359 R0\
    03.1172;30820 R003.1152;31342 R003.1173;31365 R003.1154;31463 R003.1174;31500 R003.1156;31467 \
    R003.1175;31507 R003.1158;31585 R003.1176;31616 R003.1160"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05821 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1555099) 33554432, degreeTerms% "05821 1;05825 -\
    1;17942 -1;18512 -1;18542 -1;19335 -1;22483 -1;22578 -1;22599 -1;23169 -1;25982 -1;26161 -1;26\
    718 -1;26850 -1;30302 -1;30332 -1;30748 -1;30785 -1;26006 -1;26752 -1;26195 -1;26884 -1;30313 \
    -1;30765 -1;30359 -1;30820 -1;31391 -1;31445 -1;31463 -1;31500 -1;31530 -1;31574 -1;31585 -1;3\
    1616 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05825 R003.1128;17942 R003.1177;18512 R003.1131;18542 R003.1162;19335 R003.1132;22483 R003.117\
    8;22578 R003.1135;22599 R003.1164;23169 R003.1136;25982 R003.1179;26161 R003.1139;26718 R003.1\
    166;26850 R003.1140;30302 R003.1180;30332 R003.1143;30748 R003.1168;30785 R003.1144;26006 R003\
    .1181;26752 R003.1147;26195 R003.1170;26884 R003.1148;30313 R003.1182;30765 R003.1151;30359 R0\
    03.1172;30820 R003.1152;31391 R003.1183;31445 R003.1155;31463 R003.1174;31500 R003.1156;31530 \
    R003.1184;31574 R003.1159;31585 R003.1176;31616 R003.1160"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05821 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (246687) 67108864, degreeTerms% "05821 1;0582\
    4 -1;17957 -1;18521 -1;18547 -1;19342 -1;22483 -1;22578 -1;22599 -1;23169 -1;25991 -1;2618\
    0 -1;26728 -1;26860 -1;30302 -1;30332 -1;30748 -1;30785 -1;26024 -1;26758 -1;26206 -1;2689\
    0 -1;30313 -1;30765 -1;30359 -1;30820 -1;31398 -1;31452 -1;31467 -1;31507 -1;31530 -1;3157\
    4 -1;31585 -1;31616 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05824 R003.1128;17957 R003.1185;18521 R003.1133;18547 R003.1163;19342 R003.1134;22483 R003.117\
    8;22578 R003.1135;22599 R003.1164;23169 R003.1136;25991 R003.1186;26180 R003.1141;26728 R003.1\
    167;26860 R003.1142;30302 R003.1180;30332 R003.1143;30748 R003.1168;30785 R003.1144;26024 R003\
    .1187;26758 R003.1149;26206 R003.1171;26890 R003.1150;30313 R003.1182;30765 R003.1151;30359 R0\
    03.1172;30820 R003.1152;31398 R003.1188;31452 R003.1157;31467 R003.1175;31507 R003.1158;31530 \
    R003.1184;31574 R003.1159;31585 R003.1176;31616 R003.1160"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05821 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-555059) 33554432, degreeTerms% "05821 1;05823 -\
    1;21903 -1;22326 -1;24268 -1;24333 -1;25982 -1;26161 -1;26718 -1;26850 -1;25991 -1;26180 -1;26\
    728 -1;26860 -1;30302 -1;30332 -1;30748 -1;30785 -1;31299 -1;31331 -1;31342 -1;31365 -1;31391 \
    -1;31445 -1;31463 -1;31500 -1;31398 -1;31452 -1;31467 -1;31507 -1;31530 -1;31574 -1;31585 -1;3\
    1616 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05823 R003.1128;21903 R003.1189;22326 R003.1137;24268 R003.1165;24333 R003.1138;25982 R003.117\
    9;26161 R003.1139;26718 R003.1166;26850 R003.1140;25991 R003.1186;26180 R003.1141;26728 R003.1\
    167;26860 R003.1142;30302 R003.1180;30332 R003.1143;30748 R003.1168;30785 R003.1144;31299 R003\
    .1190;31331 R003.1153;31342 R003.1173;31365 R003.1154;31391 R003.1183;31445 R003.1155;31463 R0\
    03.1174;31500 R003.1156;31398 R003.1188;31452 R003.1157;31467 R003.1175;31507 R003.1158;31530 \
    R003.1184;31574 R003.1159;31585 R003.1176;31616 R003.1160"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05821 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-111851) 8388608, degreeTerms% "05821 1;0582\
    2 -1;21923 -1;24286 -1;22353 -1;24353 -1;26006 -1;26752 -1;26195 -1;26884 -1;26024 -1;2675\
    8 -1;26206 -1;26890 -1;30313 -1;30765 -1;30359 -1;30820 -1;31299 -1;31331 -1;31342 -1;3136\
    5 -1;31391 -1;31445 -1;31463 -1;31500 -1;31398 -1;31452 -1;31467 -1;31507 -1;31530 -1;3157\
    4 -1;31585 -1;31616 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05822 R003.1128;21923 R003.1191;24286 R003.1145;22353 R003.1169;24353 R003.1146;26006 R003.118\
    1;26752 R003.1147;26195 R003.1170;26884 R003.1148;26024 R003.1187;26758 R003.1149;26206 R003.1\
    171;26890 R003.1150;30313 R003.1182;30765 R003.1151;30359 R003.1172;30820 R003.1152;31299 R003\
    .1190;31331 R003.1153;31342 R003.1173;31365 R003.1154;31391 R003.1183;31445 R003.1155;31463 R0\
    03.1174;31500 R003.1156;31398 R003.1188;31452 R003.1157;31467 R003.1175;31507 R003.1158;31530 \
    R003.1184;31574 R003.1159;31585 R003.1176;31616 R003.1160"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00639 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1401303) 33554432, degreeTerms% "00639 1;00642 \
    -1;02062 -1;03124 -1;02873 -2;03574 -2;03400 -1;03734 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00642 P001.0478;02062 P002.0780;02873 P002.0817;02873 P002.0821;03400 P002.0771;03124 P002.078\
    1;03574 P002.0813;03574 P002.0822;03734 P002.0775"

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

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00639 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2171667) 67108864, degreeTerms% "00639 1;00640 \
    -1;02273 -1;03124 -1;03012 -2;03574 -2;03484 -1;03734 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00640 P001.0478;02273 P002.0814;03012 P002.0820;03012 P002.0829;03484 P003.1007;03124 P002.078\
    1;03574 P002.0813;03574 P002.0822;03734 P002.0775"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00639 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-800441) 33554432, degreeTerms% "00639 1;00648 -\
    1;01586 -1;02873 -1;03012 -1;03574 -1;01812 -1;03400 -1;03484 -1;03734 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00648 P003.0998;01586 P002.0776;01812 P002.0909;02873 P002.0817;03400 P002.0771;03012 P002.082\
    0;03484 P003.1007;03574 P002.0813;03734 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-800441) 33554432, degreeTerms% "00639 1;00648 -\
    1;01586 -1;02873 -1;03012 -1;03574 -1;01812 -1;03400 -1;03484 -1;03734 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02263 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2230899) 67108864, degreeTerms% "02263 1;02265 \
    -1;05833 -1;06777 -1;08828 -2;09315 -2;12117 -1;12231 -1;12758 -1;13014 -1;13614 -2;13817 -2;1\
    4047 -1;14323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02265 P003.0966;05833 P003.1006;06777 P003.0971;08828 P003.0985;09315 P003.0972;08828 P003.099\
    2;09315 P003.0973;12117 P003.0986;12231 P003.0974;12758 P003.1003;13014 P003.0979;13614 P003.0\
    989;13817 P003.0980;13614 P003.0994;13817 P003.0981;14047 P003.0990;14323 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02263 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2613) 8388608, degreeTerms% "02263 1;02273 -1;\
    04639 -1;06777 -1;06630 -2;09315 -2;09084 -1;12231 -1;12442 -1;13014 -1;12718 -2;13817 -2;1345\
    0 -1;14323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02273 P003.0966;04639 P003.0967;06630 P003.0968;06630 P003.0969;09084 P003.0970;06777 P003.097\
    1;09315 P003.0972;09315 P003.0973;12231 P003.0974;12442 P003.0975;12718 P003.0976;12718 P003.1\
    002;13450 P003.0978;13014 P003.0979;13817 P003.0980;13817 P003.0981;14323 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02263 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-639097) 16777216, degreeTerms% "02263 1;02268 \
    -1;05335 -1;08828 -1;06630 -1;09315 -1;07543 -1;12117 -1;09084 -1;12231 -1;09961 -1;13614 -1;1\
    2718 -1;13817 -1;11054 -1;14047 -1;13450 -1;14323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02268 P003.1001;05335 P003.0983;06630 P003.0968;07543 P003.0984;09084 P003.0970;08828 P003.098\
    5;09315 P003.0972;12117 P003.0986;12231 P003.0974;09961 P003.0987;12718 P003.0976;11054 P003.0\
    988;13450 P003.0978;13614 P003.0989;13817 P003.0980;14047 P003.0990;14323 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-639097) 16777216, degreeTerms% "02263 1;02268 \
    -1;05335 -1;08828 -1;06630 -1;09315 -1;07543 -1;12117 -1;09084 -1;12231 -1;09961 -1;13614 -1;1\
    2718 -1;13817 -1;11054 -1;14047 -1;13450 -1;14323 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02263 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-7983301) 67108864, degreeTerms% "02263 1;0\
    2264 -1;08652 -1;12758 -1;12442 -1;13014 -1;09961 -2;13614 -2;12718 -2;13817 -2;11054 -1;1\
    4047 -1;13450 -1;14323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02264 P003.0966;08652 P003.0997;12442 P003.0975;09961 P003.0987;12718 P003.0976;09961 P003.099\
    3;12718 P003.1002;11054 P003.0988;13450 P003.0978;12758 P003.1003;13014 P003.0979;13614 P003.0\
    989;13817 P003.0980;13614 P003.0994;13817 P003.0981;14047 P003.0990;14323 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02052 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (948549) 67108864, degreeTerms% "02052 1;02062 -\
    1;04568 -1;06666 -1;06413 -2;09188 -2;08917 -1;12145 -1;12380 -1;12884 -1;12652 -2;13671 -2;13\
    422 -1;14250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02062 P003.0966;04568 P003.0967;06413 P003.0968;06413 P003.0969;08917 P003.0970;06666 P003.097\
    1;09188 P003.0972;09188 P003.0973;12145 P003.0974;12380 P003.0975;12652 P003.0999;12652 P003.0\
    977;13422 P003.1000;12884 P003.0979;13671 P003.0980;13671 P003.0981;14250 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02052 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1604513) 33554432, degreeTerms% "02052 1;0\
    2054 -1;05832 -1;06666 -1;08667 -2;09188 -2;12027 -1;12145 -1;12756 -1;12884 -1;13468 -2;1\
    3671 -2;13974 -1;14250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02054 P003.0966;05832 P003.0995;06666 P003.0971;08667 P003.0985;09188 P003.0972;08667 P003.099\
    2;09188 P003.0973;12027 R003.1126;12145 P003.0974;12756 P003.0996;12884 P003.0979;13468 P003.0\
    989;13671 P003.0980;13468 P003.0994;13671 P003.0981;13974 P003.0990;14250 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06304


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02052 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (506707) 67108864, degreeTerms% "02052 1;0205\
    7 -1;05244 -1;06413 -1;08667 -1;09188 -1;07511 -1;08917 -1;12027 -1;12145 -1;09877 -1;1265\
    2 -1;13468 -1;13671 -1;11016 -1;13422 -1;13974 -1;14250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02057 P003.1001;05244 P003.0983;06413 P003.0968;07511 R003.1127;08917 P003.0970;08667 P003.098\
    5;09188 P003.0972;12027 R003.1126;12145 P003.0974;09877 P003.0987;12652 P003.0999;11016 P003.0\
    988;13422 P003.1000;13468 P003.0989;13671 P003.0980;13974 P003.0990;14250 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (506707) 67108864, degreeTerms% "02052 1;0205\
    7 -1;05244 -1;06413 -1;08667 -1;09188 -1;07511 -1;08917 -1;12027 -1;12145 -1;09877 -1;1265\
    2 -1;13468 -1;13671 -1;11016 -1;13422 -1;13974 -1;14250 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02052 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-741543) 33554432, degreeTerms% "02052 1;02053 -\
    1;08632 -1;12380 -1;12756 -1;12884 -1;09877 -2;12652 -2;13468 -2;13671 -2;11016 -1;13422 -1;13\
    974 -1;14250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02053 P003.0966;08632 P003.0997;12380 P003.0975;09877 P003.0987;12652 P003.0999;09877 P003.099\
    3;12652 P003.0977;11016 P003.0988;13422 P003.1000;12756 P003.0996;12884 P003.0979;13468 P003.0\
    989;13671 P003.0980;13468 P003.0994;13671 P003.0981;13974 P003.0990;14250 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05828 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1512417) 33554432, degreeTerms% "05828 1;05833 \
    -1;16467 -1;17237 -1;18513 -2;19336 -2;22579 -1;23170 -1;22327 -1;24334 -1;26163 -2;26851 -2;3\
    0333 -1;30786 -1;24287 -1;24354 -1;26753 -2;26885 -2;30766 -1;30821 -1;31332 -1;31366 -1;3144\
    6 -2;31501 -2;31575 -1;31617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05833 R003.1128;16467 R003.1129;17237 R003.1130;18513 R003.1131;19336 R003.1132;18513 R003.113\
    3;19336 R003.1134;22579 R003.1135;23170 R003.1136;22327 R003.1137;24334 R003.1138;26163 R003.1\
    139;26851 R003.1140;26163 R003.1141;26851 R003.1142;30333 R003.1143;30786 R003.1144;24287 R003\
    .1145;24354 R003.1146;26753 R003.1147;26885 R003.1148;26753 R003.1149;26885 R003.1150;30766 R0\
    03.1151;30821 R003.1152;31332 R003.1153;31366 R003.1154;31446 R003.1155;31501 R003.1156;31446 \
    R003.1157;31501 R003.1158;31575 R003.1159;31617 R003.1160"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05828 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1116281) 8388608, degreeTerms% "05828 1;05832 -\
    1;16479 -1;17237 -1;18543 -2;19336 -2;22600 -1;23170 -1;24269 -1;24334 -1;26719 -2;26851 -2;30\
    749 -1;30786 -1;22354 -1;24354 -1;26197 -2;26885 -2;30360 -1;30821 -1;31343 -1;31366 -1;31464 \
    -2;31501 -2;31586 -1;31617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05832 R003.1128;16479 R003.1161;17237 R003.1130;18543 R003.1162;19336 R003.1132;18543 R003.116\
    3;19336 R003.1134;22600 R003.1164;23170 R003.1136;24269 R003.1165;24334 R003.1138;26719 R003.1\
    166;26851 R003.1140;26719 R003.1167;26851 R003.1142;30749 R003.1168;30786 R003.1144;22354 R003\
    .1169;24354 R003.1146;26197 R003.1170;26885 R003.1148;26197 R003.1171;26885 R003.1150;30360 R0\
    03.1172;30821 R003.1152;31343 R003.1173;31366 R003.1154;31464 R003.1174;31501 R003.1156;31464 \
    R003.1175;31501 R003.1158;31586 R003.1176;31617 R003.1160"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05828 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (116981) 67108864, degreeTerms% "05828 1;0583\
    1 -1;17946 -1;18513 -1;18543 -1;19336 -1;22484 -1;22579 -1;22600 -1;23170 -1;25983 -1;2616\
    3 -1;26719 -1;26851 -1;30303 -1;30333 -1;30749 -1;30786 -1;26010 -1;26753 -1;26197 -1;2688\
    5 -1;30314 -1;30766 -1;30360 -1;30821 -1;31392 -1;31446 -1;31464 -1;31501 -1;31531 -1;3157\
    5 -1;31586 -1;31617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05831 R003.1192;17946 R003.1177;18513 R003.1131;18543 R003.1162;19336 R003.1132;22484 R003.117\
    8;22579 R003.1135;22600 R003.1164;23170 R003.1136;25983 R003.1179;26163 R003.1139;26719 R003.1\
    166;26851 R003.1140;30303 R003.1180;30333 R003.1143;30749 R003.1168;30786 R003.1144;26010 R003\
    .1181;26753 R003.1147;26197 R003.1170;26885 R003.1148;30314 R003.1182;30766 R003.1151;30360 R0\
    03.1172;30821 R003.1152;31392 R003.1183;31446 R003.1155;31464 R003.1174;31501 R003.1156;31531 \
    R003.1184;31575 R003.1159;31586 R003.1176;31617 R003.1160"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (116981) 67108864, degreeTerms% "05828 1;0583\
    1 -1;17946 -1;18513 -1;18543 -1;19336 -1;22484 -1;22579 -1;22600 -1;23170 -1;25983 -1;2616\
    3 -1;26719 -1;26851 -1;30303 -1;30333 -1;30749 -1;30786 -1;26010 -1;26753 -1;26197 -1;2688\
    5 -1;30314 -1;30766 -1;30360 -1;30821 -1;31392 -1;31446 -1;31464 -1;31501 -1;31531 -1;3157\
    5 -1;31586 -1;31617 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05828 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1338661) 67108864, degreeTerms% "05828 1;05830 \
    -1;21904 -1;22327 -1;24269 -1;24334 -1;25983 -2;26163 -2;26719 -2;26851 -2;30303 -1;30333 -1;3\
    0749 -1;30786 -1;31300 -1;31332 -1;31343 -1;31366 -1;31392 -2;31446 -2;31464 -2;31501 -2;3153\
    1 -1;31575 -1;31586 -1;31617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05830 R003.1128;21904 R003.1189;22327 R003.1137;24269 R003.1165;24334 R003.1138;25983 R003.117\
    9;26163 R003.1139;26719 R003.1166;26851 R003.1140;25983 R003.1186;26163 R003.1141;26719 R003.1\
    167;26851 R003.1142;30303 R003.1180;30333 R003.1143;30749 R003.1168;30786 R003.1144;31300 R003\
    .1190;31332 R003.1153;31343 R003.1173;31366 R003.1154;31392 R003.1183;31446 R003.1155;31464 R0\
    03.1174;31501 R003.1156;31392 R003.1188;31446 R003.1157;31464 R003.1175;31501 R003.1158;31531 \
    R003.1184;31575 R003.1159;31586 R003.1176;31617 R003.1160"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05828 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (138765) 67108864, degreeTerms% "05828 1;0582\
    9 -1;21924 -1;24287 -1;22354 -1;24354 -1;26010 -2;26753 -2;26197 -2;26885 -2;30314 -1;3076\
    6 -1;30360 -1;30821 -1;31300 -1;31332 -1;31343 -1;31366 -1;31392 -2;31446 -2;31464 -2;3150\
    1 -2;31531 -1;31575 -1;31586 -1;31617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05829 R003.1128;21924 R003.1191;24287 R003.1145;22354 R003.1169;24354 R003.1146;26010 R003.118\
    1;26753 R003.1147;26197 R003.1170;26885 R003.1148;26010 R003.1187;26753 R003.1149;26197 R003.1\
    171;26885 R003.1150;30314 R003.1182;30766 R003.1151;30360 R003.1172;30821 R003.1152;31300 R003\
    .1190;31332 R003.1153;31343 R003.1173;31366 R003.1154;31392 R003.1183;31446 R003.1155;31464 R0\
    03.1174;31501 R003.1156;31392 R003.1188;31446 R003.1157;31464 R003.1175;31501 R003.1158;31531 \
    R003.1184;31575 R003.1159;31586 R003.1176;31617 R003.1160"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02068 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-883207) 33554432, degreeTerms% "02068 1;02082 -\
    1;04574 -1;06680 -1;06427 -1;09194 -1;06476 -1;09234 -1;08930 -1;12151 -1;12343 -1;12891 -1;12\
    659 -1;13678 -1;12680 -1;13732 -1;13428 -1;14256 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02082 P003.0966;04574 P003.0967;06427 P003.0968;06476 P003.0969;08930 P003.0970;06680 P003.097\
    1;09194 P003.0972;09234 P003.0973;12151 P003.0974;12343 P003.0975;12659 P003.0999;12680 P003.0\
    977;13428 P003.1000;12891 P003.0979;13678 P003.0980;13732 P003.0981;14256 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02068 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1455779) 33554432, degreeTerms% "02068 1;0\
    2070 -1;05839 -1;06680 -1;08674 -1;09194 -1;08723 -1;09234 -1;12032 -1;12151 -1;12763 -1;1\
    2891 -1;13475 -1;13678 -1;13529 -1;13732 -1;13980 -1;14256 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02070 P003.0966;05839 P003.0995;06680 P003.0971;08674 P003.0985;09194 P003.0972;08723 P003.099\
    2;09234 P003.0973;12032 R003.1126;12151 P003.0974;12763 P003.0996;12891 P003.0979;13475 P003.0\
    989;13678 P003.0980;13529 P003.0994;13732 P003.0981;13980 P003.0990;14256 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02068 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2835505) 67108864, degreeTerms% "02068 1;0\
    2077 -1;05251 -1;06427 -1;08674 -1;09194 -1;07523 -1;08930 -1;12032 -1;12151 -1;09891 -1;1\
    2659 -1;13475 -1;13678 -1;11034 -1;13428 -1;13980 -1;14256 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02077 P003.0966;05251 P003.0983;06427 P003.0968;07523 R003.1127;08930 P003.0970;08674 P003.098\
    5;09194 P003.0972;12032 R003.1126;12151 P003.0974;09891 P003.0987;12659 P003.0999;11034 P003.0\
    988;13428 P003.1000;13475 P003.0989;13678 P003.0980;13980 P003.0990;14256 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02068 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-121927) 4194304, degreeTerms% "02068 1;02073 -\
    1;05377 -1;06476 -1;08723 -1;09234 -1;07523 -1;08930 -1;12032 -1;12151 -1;09996 -1;12680 -1;13\
    529 -1;13732 -1;11034 -1;13428 -1;13980 -1;14256 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02073 P003.0966;05377 P003.0991;06476 P003.0969;07523 R003.1127;08930 P003.0970;08723 P003.099\
    2;09234 P003.0973;12032 R003.1126;12151 P003.0974;09996 P003.0993;12680 P003.0977;11034 P003.0\
    988;13428 P003.1000;13529 P003.0994;13732 P003.0981;13980 P003.0990;14256 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02068 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1197251) 33554432, degreeTerms% "02068 1;0\
    2069 -1;08558 -1;12343 -1;12763 -1;12891 -1;09891 -1;12659 -1;13475 -1;13678 -1;09996 -1;1\
    2680 -1;13529 -1;13732 -1;11034 -1;13428 -1;13980 -1;14256 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02069 P003.0966;08558 P003.0997;12343 P003.0975;09891 P003.0987;12659 P003.0999;09996 P003.099\
    3;12680 P003.0977;11034 P003.0988;13428 P003.1000;12763 P003.0996;12891 P003.0979;13475 P003.0\
    989;13678 P003.0980;13529 P003.0994;13732 P003.0981;13980 P003.0990;14256 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05834 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2318609) 67108864, degreeTerms% "05834 1;0\
    5840 -1;16468 -1;17239 -1;18515 -1;19337 -1;18523 -1;19344 -1;22581 -1;23171 -1;22329 -1;2\
    4335 -1;26164 -1;26852 -1;26181 -1;26861 -1;30334 -1;30787 -1;24282 -1;24355 -1;26754 -1;2\
    6886 -1;26759 -1;26891 -1;30767 -1;30822 -1;31333 -1;31367 -1;31447 -1;31502 -1;31453 -1;3\
    1508 -1;31576 -1;31618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05840 R003.1128;16468 R003.1129;17239 R003.1130;18515 R003.1131;19337 R003.1132;18523 R003.113\
    3;19344 R003.1134;22581 R003.1135;23171 R003.1136;22329 R003.1137;24335 R003.1138;26164 R003.1\
    139;26852 R003.1140;26181 R003.1141;26861 R003.1142;30334 R003.1143;30787 R003.1144;24282 R003\
    .1145;24355 R003.1146;26754 R003.1147;26886 R003.1148;26759 R003.1149;26891 R003.1150;30767 R0\
    03.1151;30822 R003.1152;31333 R003.1153;31367 R003.1154;31447 R003.1155;31502 R003.1156;31453 \
    R003.1157;31508 R003.1158;31576 R003.1159;31618 R003.1160"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05834 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-366219) 33554432, degreeTerms% "05834 1;05\
    839 -1;16480 -1;17239 -1;18544 -1;19337 -1;18548 -1;19344 -1;22601 -1;23171 -1;24270 -1;24\
    335 -1;26720 -1;26852 -1;26729 -1;26861 -1;30750 -1;30787 -1;22348 -1;24355 -1;26196 -1;26\
    886 -1;26202 -1;26891 -1;30361 -1;30822 -1;31344 -1;31367 -1;31465 -1;31502 -1;31468 -1;31\
    508 -1;31587 -1;31618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05839 R003.1128;16480 R003.1161;17239 R003.1130;18544 R003.1162;19337 R003.1132;18548 R003.116\
    3;19344 R003.1134;22601 R003.1164;23171 R003.1136;24270 R003.1165;24335 R003.1138;26720 R003.1\
    166;26852 R003.1140;26729 R003.1167;26861 R003.1142;30750 R003.1168;30787 R003.1144;22348 R003\
    .1169;24355 R003.1146;26196 R003.1170;26886 R003.1148;26202 R003.1171;26891 R003.1150;30361 R0\
    03.1172;30822 R003.1152;31344 R003.1173;31367 R003.1154;31465 R003.1174;31502 R003.1156;31468 \
    R003.1175;31508 R003.1158;31587 R003.1176;31618 R003.1160"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06320


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05834 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-186317) 67108864, degreeTerms% "05834 1;05838 -\
    1;17947 -1;18515 -1;18544 -1;19337 -1;22485 -1;22581 -1;22601 -1;23171 -1;25984 -1;26164 -1;26\
    720 -1;26852 -1;30304 -1;30334 -1;30750 -1;30787 -1;26009 -1;26754 -1;26196 -1;26886 -1;30315 \
    -1;30767 -1;30361 -1;30822 -1;31393 -1;31447 -1;31465 -1;31502 -1;31532 -1;31576 -1;31587 -1;3\
    1618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05838 R003.1128;17947 R003.1177;18515 R003.1131;18544 R003.1162;19337 R003.1132;22485 R003.117\
    8;22581 R003.1135;22601 R003.1164;23171 R003.1136;25984 R003.1179;26164 R003.1139;26720 R003.1\
    166;26852 R003.1140;30304 R003.1180;30334 R003.1143;30750 R003.1168;30787 R003.1144;26009 R003\
    .1181;26754 R003.1147;26196 R003.1170;26886 R003.1148;30315 R003.1182;30767 R003.1151;30361 R0\
    03.1172;30822 R003.1152;31393 R003.1183;31447 R003.1155;31465 R003.1174;31502 R003.1156;31532 \
    R003.1184;31576 R003.1159;31587 R003.1176;31618 R003.1160"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05834 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2086217) 67108864, degreeTerms% "05834 1;05\
    837 -1;17958 -1;18523 -1;18548 -1;19344 -1;22485 -1;22581 -1;22601 -1;23171 -1;25992 -1;26\
    181 -1;26729 -1;26861 -1;30304 -1;30334 -1;30750 -1;30787 -1;26022 -1;26759 -1;26202 -1;26\
    891 -1;30315 -1;30767 -1;30361 -1;30822 -1;31399 -1;31453 -1;31468 -1;31508 -1;31532 -1;31\
    576 -1;31587 -1;31618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05837 R003.1128;17958 R003.1185;18523 R003.1133;18548 R003.1163;19344 R003.1134;22485 R003.117\
    8;22581 R003.1135;22601 R003.1164;23171 R003.1136;25992 R003.1186;26181 R003.1141;26729 R003.1\
    167;26861 R003.1142;30304 R003.1180;30334 R003.1143;30750 R003.1168;30787 R003.1144;26022 R003\
    .1187;26759 R003.1149;26202 R003.1171;26891 R003.1150;30315 R003.1182;30767 R003.1151;30361 R0\
    03.1172;30822 R003.1152;31399 R003.1188;31453 R003.1157;31468 R003.1175;31508 R003.1158;31532 \
    R003.1184;31576 R003.1159;31587 R003.1176;31618 R003.1160"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05834 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-37501) 16777216, degreeTerms% "05834 1;0583\
    6 -1;21905 -1;22329 -1;24270 -1;24335 -1;25984 -1;26164 -1;26720 -1;26852 -1;25992 -1;2618\
    1 -1;26729 -1;26861 -1;30304 -1;30334 -1;30750 -1;30787 -1;31301 -1;31333 -1;31344 -1;3136\
    7 -1;31393 -1;31447 -1;31465 -1;31502 -1;31399 -1;31453 -1;31468 -1;31508 -1;31532 -1;3157\
    6 -1;31587 -1;31618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05836 R003.1128;21905 R003.1189;22329 R003.1137;24270 R003.1165;24335 R003.1138;25984 R003.117\
    9;26164 R003.1139;26720 R003.1166;26852 R003.1140;25992 R003.1186;26181 R003.1141;26729 R003.1\
    167;26861 R003.1142;30304 R003.1180;30334 R003.1143;30750 R003.1168;30787 R003.1144;31301 R003\
    .1190;31333 R003.1153;31344 R003.1173;31367 R003.1154;31393 R003.1183;31447 R003.1155;31465 R0\
    03.1174;31502 R003.1156;31399 R003.1188;31453 R003.1157;31468 R003.1175;31508 R003.1158;31532 \
    R003.1184;31576 R003.1159;31587 R003.1176;31618 R003.1160"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05834 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-525197) 8388608, degreeTerms% "05834 1;0583\
    5 -1;21918 -1;24282 -1;22348 -1;24355 -1;26009 -1;26754 -1;26196 -1;26886 -1;26022 -1;2675\
    9 -1;26202 -1;26891 -1;30315 -1;30767 -1;30361 -1;30822 -1;31301 -1;31333 -1;31344 -1;3136\
    7 -1;31393 -1;31447 -1;31465 -1;31502 -1;31399 -1;31453 -1;31468 -1;31508 -1;31532 -1;3157\
    6 -1;31587 -1;31618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05835 R003.1128;21918 R003.1191;24282 R003.1145;22348 R003.1169;24355 R003.1146;26009 R003.118\
    1;26754 R003.1147;26196 R003.1170;26886 R003.1148;26022 R003.1187;26759 R003.1149;26202 R003.1\
    171;26891 R003.1150;30315 R003.1182;30767 R003.1151;30361 R003.1172;30822 R003.1152;31301 R003\
    .1190;31333 R003.1153;31344 R003.1173;31367 R003.1154;31393 R003.1183;31447 R003.1155;31465 R0\
    03.1174;31502 R003.1156;31399 R003.1188;31453 R003.1157;31468 R003.1175;31508 R003.1158;31532 \
    R003.1184;31576 R003.1159;31587 R003.1176;31618 R003.1160"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00614 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-274115) 33554432, degreeTerms% "00614 1;00615 -\
    1;02124 -1;03162 -1;02831 -1;03543 -1;03041 -1;03619 -1;03379 -1;03721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00615 P001.0604;02124 P002.0780;02831 P002.0817;03041 P002.0770;03379 P002.0771;03162 P002.078\
    1;03543 P002.0813;03619 P002.0774;03721 P002.0775"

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

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-274115) 33554432, degreeTerms% "00614 1;00615 -\
    1;02124 -1;03162 -1;02831 -1;03543 -1;03041 -1;03619 -1;03379 -1;03721 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00614 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-920633) 8388608, degreeTerms% "00614 1;0062\
    6 -1;01547 -1;02831 -2;03543 -1;01797 -1;03379 -2;03721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00626 P001.0478;01547 P002.0776;01797 P002.0769;02831 P002.0817;03379 P002.0771;02831 P002.082\
    0;03379 P002.0773;03543 P002.0813;03721 P002.0775"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00614 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2098097) 33554432, degreeTerms% "00614 1;00619 \
    -1;01684 -1;03041 -2;03619 -1;01797 -1;03379 -2;03721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00619 P001.0478;01684 P002.0768;01797 P002.0769;03041 P002.0770;03379 P002.0771;03041 P002.077\
    2;03379 P002.0773;03619 P002.0774;03721 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02110 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-374721) 67108864, degreeTerms% "02110 1;02112 -\
    1;05845 -1;06687 -1;08681 -1;09200 -1;08751 -1;09262 -1;12045 -1;12164 -1;12784 -1;12912 -1;13\
    501 -1;13704 -1;13562 -1;13765 -1;13994 -1;14270 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02112 P003.0966;05845 P003.0995;06687 P003.0971;08681 P003.0985;09200 P003.0972;08751 P003.099\
    2;09262 P003.0973;12045 P003.0986;12164 P003.0974;12784 P003.0996;12912 P003.0979;13501 P003.0\
    989;13704 P003.0980;13562 P003.0994;13765 P003.0981;13994 P003.0990;14270 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02110 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1238069) 67108864, degreeTerms% "02110 1;02124 \
    -1;04586 -1;06687 -1;06441 -1;09200 -1;06504 -1;09262 -1;08951 -1;12164 -1;12397 -1;12912 -1;1\
    2658 -1;13704 -1;12705 -1;13765 -1;13427 -1;14270 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02124 P003.0966;04586 P003.0967;06441 P003.0968;06504 P003.0969;08951 P003.0970;06687 P003.097\
    1;09200 P003.0972;09262 P003.0973;12164 P003.0974;12397 P003.0975;12658 P003.0976;12705 P003.0\
    977;13427 P003.0978;12912 P003.0979;13704 P003.0980;13765 P003.0981;14270 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02110 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1292563) 67108864, degreeTerms% "02110 1;02119 \
    -1;05230 -1;08681 -1;06441 -1;09200 -1;07505 -1;12045 -1;08951 -1;12164 -1;09870 -1;13501 -1;1\
    2658 -1;13704 -1;11009 -1;13994 -1;13427 -1;14270 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02119 P003.0966;05230 P003.0983;06441 P003.0968;07505 P003.0984;08951 P003.0970;08681 P003.098\
    5;09200 P003.0972;12045 P003.0986;12164 P003.0974;09870 P003.0987;12658 P003.0976;11009 P003.0\
    988;13427 P003.0978;13501 P003.0989;13704 P003.0980;13994 P003.0990;14270 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02110 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-129187) 33554432, degreeTerms% "02110 1;02115 \
    -1;05384 -1;08751 -1;06504 -1;09262 -1;07505 -1;12045 -1;08951 -1;12164 -1;09989 -1;13562 -1;1\
    2705 -1;13765 -1;11009 -1;13994 -1;13427 -1;14270 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02115 P003.0966;05384 P003.0991;06504 P003.0969;07505 P003.0984;08951 P003.0970;08751 P003.099\
    2;09262 P003.0973;12045 P003.0986;12164 P003.0974;09989 P003.0993;12705 P003.0977;11009 P003.0\
    988;13427 P003.0978;13562 P003.0994;13765 P003.0981;13994 P003.0990;14270 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02110 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-194791) 33554432, degreeTerms% "02110 1;02111 \
    -1;08625 -1;12784 -1;12397 -1;12912 -1;09870 -1;13501 -1;12658 -1;13704 -1;09989 -1;13562 -1;1\
    2705 -1;13765 -1;11009 -1;13994 -1;13427 -1;14270 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02111 P003.0966;08625 P003.0997;12397 P003.0975;09870 P003.0987;12658 P003.0976;09989 P003.099\
    3;12705 P003.0977;11009 P003.0988;13427 P003.0978;12784 P003.0996;12912 P003.0979;13501 P003.0\
    989;13704 P003.0980;13562 P003.0994;13765 P003.0981;13994 P003.0990;14270 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05841 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-434193) 8388608, degreeTerms% "05841 1;05845 -\
    1;16469 -1;17240 -1;18516 -1;19338 -1;18525 -1;19345 -1;22582 -1;23172 -1;22332 -1;24337 -2;26\
    165 -1;26854 -2;26184 -1;26864 -2;30338 -1;30792 -2;24272 -1;26722 -1;26732 -1;30752 -1;31334 \
    -1;31368 -1;31448 -1;31503 -1;31455 -1;31509 -1;31577 -1;31619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05845 R003.1193;16469 R003.1129;17240 R003.1130;18516 R003.1131;19338 R003.1132;18525 R003.113\
    3;19345 R003.1134;22582 R003.1135;23172 R003.1136;22332 R003.1137;24337 R003.1138;26165 R003.1\
    139;26854 R003.1140;26184 R003.1141;26864 R003.1142;30338 R003.1143;30792 R003.1144;24272 R003\
    .1145;24337 R003.1146;26722 R003.1147;26854 R003.1148;26732 R003.1149;26864 R003.1150;30752 R0\
    03.1151;30792 R003.1152;31334 R003.1153;31368 R003.1154;31448 R003.1155;31503 R003.1156;31455 \
    R003.1157;31509 R003.1158;31577 R003.1159;31619 R003.1160"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05841 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-434193) 8388608, degreeTerms% "05841 1;05845 -\
    1;16469 -1;17240 -1;18516 -1;19338 -1;18525 -1;19345 -1;22582 -1;23172 -1;24272 -1;24337 -2;26\
    722 -1;26854 -2;26732 -1;26864 -2;30752 -1;30792 -2;22332 -1;26165 -1;26184 -1;30338 -1;31334 \
    -1;31368 -1;31448 -1;31503 -1;31455 -1;31509 -1;31577 -1;31619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05845 R003.1193;16469 R003.1129;17240 R003.1130;18516 R003.1131;19338 R003.1132;18525 R003.113\
    3;19345 R003.1134;22582 R003.1135;23172 R003.1136;22332 R003.1137;24337 R003.1138;26165 R003.1\
    139;26854 R003.1140;26184 R003.1141;26864 R003.1142;30338 R003.1143;30792 R003.1144;24272 R003\
    .1145;24337 R003.1146;26722 R003.1147;26854 R003.1148;26732 R003.1149;26864 R003.1150;30752 R0\
    03.1151;30792 R003.1152;31334 R003.1153;31368 R003.1154;31448 R003.1155;31503 R003.1156;31455 \
    R003.1157;31509 R003.1158;31577 R003.1159;31619 R003.1160"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05841 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (2760845) 67108864, degreeTerms% "05841 1;05844 \
    -1;17943 -1;18516 -2;19338 -1;22486 -1;22582 -2;23172 -1;25985 -2;26165 -2;26722 -2;26854 -2;3\
    0305 -2;30338 -2;30752 -2;30792 -2;31394 -1;31448 -2;31503 -1;31533 -1;31577 -2;31619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05844 R003.1193;17943 R003.1177;18516 R003.1131;18516 R003.1162;19338 R003.1132;22486 R003.117\
    8;22582 R003.1135;22582 R003.1164;23172 R003.1136;25985 R003.1179;26165 R003.1139;26722 R003.1\
    166;26854 R003.1140;30305 R003.1180;30338 R003.1143;30752 R003.1168;30792 R003.1144;25985 R003\
    .1181;26722 R003.1147;26165 R003.1170;26854 R003.1148;30305 R003.1182;30752 R003.1151;30338 R0\
    03.1172;30792 R003.1152;31394 R003.1183;31448 R003.1155;31448 R003.1174;31503 R003.1156;31533 \
    R003.1184;31577 R003.1159;31577 R003.1176;31619 R003.1160"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06320
end
end

/- ENReplay.Batches.Degree.B0099 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06336


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05841 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-361263) 67108864, degreeTerms% "05841 1;05843 -\
    1;17959 -1;18525 -2;19345 -1;22486 -1;22582 -2;23172 -1;25997 -2;26184 -2;26732 -2;26864 -2;30\
    305 -2;30338 -2;30752 -2;30792 -2;31400 -1;31455 -2;31509 -1;31533 -1;31577 -2;31619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05843 R003.1193;17959 R003.1185;18525 R003.1133;18525 R003.1163;19345 R003.1134;22486 R003.117\
    8;22582 R003.1135;22582 R003.1164;23172 R003.1136;25997 R003.1186;26184 R003.1141;26732 R003.1\
    167;26864 R003.1142;30305 R003.1180;30338 R003.1143;30752 R003.1168;30792 R003.1144;25997 R003\
    .1187;26732 R003.1149;26184 R003.1171;26864 R003.1150;30305 R003.1182;30752 R003.1151;30338 R0\
    03.1172;30792 R003.1152;31400 R003.1188;31455 R003.1157;31455 R003.1175;31509 R003.1158;31533 \
    R003.1184;31577 R003.1159;31577 R003.1176;31619 R003.1160"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05841 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1397283) 67108864, degreeTerms% "05841 1;05842 \
    -1;21908 -1;22332 -1;24272 -1;24337 -1;25985 -1;26165 -1;26722 -1;26854 -1;25997 -1;26184 -1;2\
    6732 -1;26864 -1;30305 -1;30338 -1;30752 -1;30792 -1;31302 -1;31334 -2;31368 -1;31394 -1;3144\
    8 -2;31503 -1;31400 -1;31455 -2;31509 -1;31533 -1;31577 -2;31619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05842 R003.1193;21908 R003.1189;22332 R003.1137;24272 R003.1165;24337 R003.1138;25985 R003.117\
    9;26165 R003.1139;26722 R003.1166;26854 R003.1140;25997 R003.1186;26184 R003.1141;26732 R003.1\
    167;26864 R003.1142;30305 R003.1180;30338 R003.1143;30752 R003.1168;30792 R003.1144;31302 R003\
    .1190;31334 R003.1153;31334 R003.1173;31368 R003.1154;31394 R003.1183;31448 R003.1155;31448 R0\
    03.1174;31503 R003.1156;31400 R003.1188;31455 R003.1157;31455 R003.1175;31509 R003.1158;31533 \
    R003.1184;31577 R003.1159;31577 R003.1176;31619 R003.1160"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05841 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1397283) 67108864, degreeTerms% "05841 1;05842 \
    -1;21908 -1;24272 -1;22332 -1;24337 -1;25985 -1;26722 -1;26165 -1;26854 -1;25997 -1;26732 -1;2\
    6184 -1;26864 -1;30305 -1;30752 -1;30338 -1;30792 -1;31302 -1;31334 -2;31368 -1;31394 -1;3144\
    8 -2;31503 -1;31400 -1;31455 -2;31509 -1;31533 -1;31577 -2;31619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05842 R003.1193;21908 R003.1189;22332 R003.1137;24272 R003.1165;24337 R003.1138;25985 R003.117\
    9;26165 R003.1139;26722 R003.1166;26854 R003.1140;25997 R003.1186;26184 R003.1141;26732 R003.1\
    167;26864 R003.1142;30305 R003.1180;30338 R003.1143;30752 R003.1168;30792 R003.1144;31302 R003\
    .1190;31334 R003.1153;31334 R003.1173;31368 R003.1154;31394 R003.1183;31448 R003.1155;31448 R0\
    03.1174;31503 R003.1156;31400 R003.1188;31455 R003.1157;31455 R003.1175;31509 R003.1158;31533 \
    R003.1184;31577 R003.1159;31577 R003.1176;31619 R003.1160"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00662 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-57091) 4194304, degreeTerms% "00662 1;00663 -1;\
    02145 -1;03175 -1;02915 -1;03595 -2;02970 -1;03429 -1;03749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00663 P003.1004;02145 P002.0780;02915 P002.0817;02970 P002.0821;03429 P002.0771;03175 P002.078\
    1;03595 P002.0813;03595 P002.0832;03749 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00662 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-57091) 4194304, degreeTerms% "00662 1;00663 -1;\
    02145 -1;03175 -1;02970 -1;03595 -2;02915 -1;03429 -1;03749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00663 P003.1004;02145 P002.0780;02915 P002.0817;02970 P002.0821;03429 P002.0771;03175 P002.078\
    1;03595 P002.0813;03595 P002.0832;03749 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00662 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-988451) 67108864, degreeTerms% "00662 1;00668 -\
    1;01607 -1;02915 -1;02970 -1;03595 -1;01825 -1;03429 -2;03749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00668 P003.1004;01607 P002.0776;01825 P002.0769;02915 P002.0817;03429 P002.0771;02970 P002.082\
    0;03429 P002.0831;03595 P002.0813;03749 P002.0775"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00662 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-988451) 67108864, degreeTerms% "00662 1;00668 -\
    1;01607 -1;02970 -1;02915 -1;03595 -1;01825 -1;03429 -2;03749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00668 P003.1004;01607 P002.0776;01825 P002.0769;02915 P002.0817;03429 P002.0771;02970 P002.082\
    0;03429 P002.0831;03595 P002.0813;03749 P002.0775"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02131 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-5610813) 67108864, degreeTerms% "02131 1;02133 \
    -1;05849 -1;06694 -1;08730 -1;09241 -1;08702 -1;09214 -1;12052 -1;12176 -1;12788 -1;12919 -1;1\
    3548 -1;13751 -1;13515 -1;13718 -1;14001 -1;14277 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02133 P003.0966;05849 P003.0995;06694 P003.0971;08702 P003.0985;09214 P003.0972;08730 P003.099\
    2;09241 P003.0973;12052 P003.0986;12176 P003.0974;12788 P003.0996;12919 P003.0979;13515 P003.0\
    989;13718 P003.0980;13548 P003.0994;13751 P003.0981;14001 P003.0990;14277 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02131 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (203101) 8388608, degreeTerms% "02131 1;02145 -1;\
    04592 -1;06694 -1;06490 -1;09241 -1;06455 -1;09214 -1;08965 -1;12176 -1;12403 -1;12919 -1;1269\
    8 -1;13751 -1;12665 -1;13718 -1;13437 -1;14277 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02145 P003.0966;04592 P003.0967;06455 P003.0968;06490 P003.0969;08965 P003.0970;06694 P003.097\
    1;09214 P003.0972;09241 P003.0973;12176 P003.0974;12403 P003.0975;12665 P003.0976;12698 P003.0\
    977;13437 P003.0978;12919 P003.0979;13718 P003.0980;13751 P003.0981;14277 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02131 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-295899) 16777216, degreeTerms% "02131 1;02136 -\
    1;05321 -1;08730 -1;06490 -1;09241 -1;07517 -1;12052 -1;08965 -1;12176 -1;09954 -1;13548 -1;12\
    698 -1;13751 -1;11027 -1;14001 -1;13437 -1;14277 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02136 P003.0966;05321 P003.0991;06490 P003.0969;07517 P003.0984;08965 P003.0970;08730 P003.099\
    2;09241 P003.0973;12052 P003.0986;12176 P003.0974;09954 P003.0993;12698 P003.0977;11027 P003.0\
    988;13437 P003.0978;13548 P003.0994;13751 P003.0981;14001 P003.0990;14277 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02131 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-56623) 67108864, degreeTerms% "02131 1;02140 -\
    1;05258 -1;08702 -1;06455 -1;09214 -1;07517 -1;12052 -1;08965 -1;12176 -1;09884 -1;13515 -1;12\
    665 -1;13718 -1;11027 -1;14001 -1;13437 -1;14277 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02140 P003.0966;05258 P003.0983;06455 P003.0968;07517 P003.0984;08965 P003.0970;08702 P003.098\
    5;09214 P003.0972;12052 P003.0986;12176 P003.0974;09884 P003.0987;12665 P003.0976;11027 P003.0\
    988;13437 P003.0978;13515 P003.0989;13718 P003.0980;14001 P003.0990;14277 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02131 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2754955) 33554432, degreeTerms% "02131 1;0\
    2132 -1;08638 -1;12788 -1;12403 -1;12919 -1;09954 -1;13548 -1;12698 -1;13751 -1;09884 -1;1\
    3515 -1;12665 -1;13718 -1;11027 -1;14001 -1;13437 -1;14277 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02132 P003.0966;08638 P003.0997;12403 P003.0975;09884 P003.0987;12665 P003.0976;09954 P003.099\
    3;12698 P003.0977;11027 P003.0988;13437 P003.0978;12788 P003.0996;12919 P003.0979;13515 P003.0\
    989;13718 P003.0980;13548 P003.0994;13751 P003.0981;14001 P003.0990;14277 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05846 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3917605) 67108864, degreeTerms% "05846 1;0\
    5849 -1;16470 -1;17241 -1;18517 -1;19339 -2;18524 -1;22583 -1;23173 -1;22333 -1;24338 -2;2\
    6167 -1;26855 -2;26182 -1;26863 -2;30339 -1;30793 -2;24273 -1;26731 -1;26723 -1;30753 -1;3\
    1335 -1;31369 -1;31449 -1;31504 -2;31454 -1;31578 -1;31620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05849 R003.1194;16470 R003.1129;17241 R003.1130;18517 R003.1131;19339 R003.1132;18524 R003.113\
    3;19339 R003.1195;22583 R003.1135;23173 R003.1136;22333 R003.1137;24338 R003.1138;26167 R003.1\
    139;26855 R003.1140;26182 R003.1141;26863 R003.1142;30339 R003.1143;30793 R003.1144;24273 R003\
    .1196;24338 R003.1197;26731 R003.1147;26863 R003.1148;26723 R003.1149;26855 R003.1150;30753 R0\
    03.1198;30793 R003.1199;31335 R003.1153;31369 R003.1154;31449 R003.1155;31504 R003.1156;31454 \
    R003.1157;31504 R003.1200;31578 R003.1159;31620 R003.1160"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05846 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3917605) 67108864, degreeTerms% "05846 1;0\
    5849 -1;16470 -1;17241 -1;18524 -1;19339 -2;18517 -1;22583 -1;23173 -1;24273 -1;24338 -2;2\
    6723 -1;26855 -2;26731 -1;26863 -2;30753 -1;30793 -2;22333 -1;26182 -1;26167 -1;30339 -1;3\
    1335 -1;31369 -1;31454 -1;31504 -2;31449 -1;31578 -1;31620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05849 R003.1194;16470 R003.1129;17241 R003.1130;18517 R003.1131;19339 R003.1132;18524 R003.113\
    3;19339 R003.1195;22583 R003.1135;23173 R003.1136;22333 R003.1137;24338 R003.1138;26167 R003.1\
    139;26855 R003.1140;26182 R003.1141;26863 R003.1142;30339 R003.1143;30793 R003.1144;24273 R003\
    .1196;24338 R003.1197;26731 R003.1147;26863 R003.1148;26723 R003.1149;26855 R003.1150;30753 R0\
    03.1198;30793 R003.1199;31335 R003.1153;31369 R003.1154;31449 R003.1155;31504 R003.1156;31454 \
    R003.1157;31504 R003.1200;31578 R003.1159;31620 R003.1160"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05846 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (380215) 67108864, degreeTerms% "05846 1;05848 -\
    1;17948 -1;18517 -1;18524 -1;19339 -1;22487 -1;22583 -2;23173 -1;25989 -1;26167 -1;26723 -1;26\
    855 -1;30306 -2;30339 -2;30753 -2;30793 -2;25993 -1;26731 -1;26182 -1;26863 -1;31395 -1;31449 \
    -1;31454 -1;31504 -1;31534 -1;31578 -2;31620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05848 R003.1194;17948 R003.1177;18517 R003.1131;18524 R003.1162;19339 R003.1132;22487 R003.117\
    8;22583 R003.1135;22583 R003.1201;23173 R003.1136;25989 R003.1179;26167 R003.1139;26723 R003.1\
    166;26855 R003.1140;30306 R003.1180;30339 R003.1143;30753 R003.1168;30793 R003.1144;25993 R003\
    .1181;26731 R003.1147;26182 R003.1170;26863 R003.1148;30306 R003.1202;30753 R003.1198;30339 R0\
    03.1203;30793 R003.1199;31395 R003.1183;31449 R003.1155;31454 R003.1174;31504 R003.1156;31534 \
    R003.1184;31578 R003.1159;31578 R003.1204;31620 R003.1160"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05846 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (380215) 67108864, degreeTerms% "05846 1;05848 -\
    1;17948 -1;18524 -1;18517 -1;19339 -1;22487 -1;22583 -2;23173 -1;25993 -1;26182 -1;26731 -1;26\
    863 -1;30306 -2;30339 -2;30753 -2;30793 -2;25989 -1;26723 -1;26167 -1;26855 -1;31395 -1;31454 \
    -1;31449 -1;31504 -1;31534 -1;31578 -2;31620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05848 R003.1194;17948 R003.1177;18517 R003.1131;18524 R003.1162;19339 R003.1132;22487 R003.117\
    8;22583 R003.1135;22583 R003.1201;23173 R003.1136;25989 R003.1179;26167 R003.1139;26723 R003.1\
    166;26855 R003.1140;30306 R003.1180;30339 R003.1143;30753 R003.1168;30793 R003.1144;25993 R003\
    .1181;26731 R003.1147;26182 R003.1170;26863 R003.1148;30306 R003.1202;30753 R003.1198;30339 R0\
    03.1203;30793 R003.1199;31395 R003.1183;31449 R003.1155;31454 R003.1174;31504 R003.1156;31534 \
    R003.1184;31578 R003.1159;31578 R003.1204;31620 R003.1160"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06352


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05846 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4480571) 67108864, degreeTerms% "05846 1;05847 \
    -1;21909 -1;22333 -1;24273 -1;24338 -1;25989 -1;26167 -1;26723 -1;26855 -1;25993 -1;26182 -1;2\
    6731 -1;26863 -1;30306 -1;30339 -1;30753 -1;30793 -1;31303 -1;31335 -2;31369 -1;31395 -2;3144\
    9 -2;31454 -2;31504 -2;31534 -1;31578 -2;31620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05847 R003.1194;21909 R003.1189;22333 R003.1137;24273 R003.1165;24338 R003.1138;25989 R003.117\
    9;26167 R003.1139;26723 R003.1166;26855 R003.1140;25993 R003.1186;26182 R003.1141;26731 R003.1\
    167;26863 R003.1142;30306 R003.1180;30339 R003.1143;30753 R003.1168;30793 R003.1144;31303 R003\
    .1190;31335 R003.1153;31335 R003.1205;31369 R003.1154;31395 R003.1183;31449 R003.1155;31454 R0\
    03.1174;31504 R003.1156;31395 R003.1206;31454 R003.1157;31449 R003.1175;31504 R003.1200;31534 \
    R003.1184;31578 R003.1159;31578 R003.1204;31620 R003.1160"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05846 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4480571) 67108864, degreeTerms% "05846 1;05847 \
    -1;21909 -1;24273 -1;22333 -1;24338 -1;25993 -1;26731 -1;26182 -1;26863 -1;25989 -1;26723 -1;2\
    6167 -1;26855 -1;30306 -1;30753 -1;30339 -1;30793 -1;31303 -1;31335 -2;31369 -1;31395 -2;3144\
    9 -2;31454 -2;31504 -2;31534 -1;31578 -2;31620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05847 R003.1194;21909 R003.1189;22333 R003.1137;24273 R003.1165;24338 R003.1138;25989 R003.117\
    9;26167 R003.1139;26723 R003.1166;26855 R003.1140;25993 R003.1186;26182 R003.1141;26731 R003.1\
    167;26863 R003.1142;30306 R003.1180;30339 R003.1143;30753 R003.1168;30793 R003.1144;31303 R003\
    .1190;31335 R003.1153;31335 R003.1205;31369 R003.1154;31395 R003.1183;31449 R003.1155;31454 R0\
    03.1174;31504 R003.1156;31395 R003.1206;31454 R003.1157;31449 R003.1175;31504 R003.1200;31534 \
    R003.1184;31578 R003.1159;31578 R003.1204;31620 R003.1160"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02184 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2627543) 33554432, degreeTerms% "02184 1;02186 \
    -1;05856 -1;06752 -1;08772 -1;09281 -1;08793 -1;09295 -1;12075 -1;12194 -1;12772 -1;12951 -1;1\
    3581 -1;13784 -1;13595 -1;13798 -1;14020 -1;14296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02186 P003.0966;05856 P003.1006;06752 P003.0971;08772 P003.0985;09281 P003.0972;08793 P003.099\
    2;09295 P003.0973;12075 P003.0986;12194 P003.0974;12772 P003.1003;12951 P003.0979;13581 P003.0\
    989;13784 P003.0980;13595 P003.0994;13798 P003.0981;14020 P003.0990;14296 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02184 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-601379) 67108864, degreeTerms% "02184 1;02198 -\
    1;04616 -1;06752 -1;06567 -1;09281 -1;06581 -1;09295 -1;09023 -1;12194 -1;12367 -1;12951 -1;12\
    725 -1;13784 -1;12730 -1;13798 -1;13455 -1;14296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02198 P003.0966;04616 P003.0967;06567 P003.0968;06581 P003.0969;09023 P003.0970;06752 P003.097\
    1;09281 P003.0972;09295 P003.0973;12194 P003.0974;12367 P003.0975;12725 P003.0976;12730 P003.0\
    977;13455 P003.0978;12951 P003.0979;13784 P003.0980;13798 P003.0981;14296 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02184 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3950971) 33554432, degreeTerms% "02184 1;02193 \
    -1;05328 -1;08772 -1;06567 -1;09281 -1;07554 -1;12075 -1;09023 -1;12194 -1;09968 -1;13581 -1;1\
    2725 -1;13784 -1;11059 -1;14020 -1;13455 -1;14296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02193 P003.0966;05328 P003.0983;06567 P003.0968;07554 P003.0984;09023 P003.0970;08772 P003.098\
    5;09281 P003.0972;12075 P003.0986;12194 P003.0974;09968 P003.0987;12725 P003.0976;11059 P003.0\
    988;13455 P003.0978;13581 P003.0989;13784 P003.0980;14020 P003.0990;14296 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02184 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-361501) 67108864, degreeTerms% "02184 1;02189 -\
    1;05398 -1;08793 -1;06581 -1;09295 -1;07554 -1;12075 -1;09023 -1;12194 -1;10017 -1;13595 -1;12\
    730 -1;13798 -1;11059 -1;14020 -1;13455 -1;14296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02189 P003.0966;05398 P003.0991;06581 P003.0969;07554 P003.0984;09023 P003.0970;08793 P003.099\
    2;09295 P003.0973;12075 P003.0986;12194 P003.0974;10017 P003.0993;12730 P003.0977;11059 P003.0\
    988;13455 P003.0978;13595 P003.0994;13798 P003.0981;14020 P003.0990;14296 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02184 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-134303) 2097152, degreeTerms% "02184 1;0218\
    5 -1;08565 -1;12772 -1;12367 -1;12951 -1;09968 -1;13581 -1;12725 -1;13784 -1;10017 -1;1359\
    5 -1;12730 -1;13798 -1;11059 -1;14020 -1;13455 -1;14296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02185 P003.0966;08565 P003.0997;12367 P003.0975;09968 P003.0987;12725 P003.0976;10017 P003.099\
    3;12730 P003.0977;11059 P003.0988;13455 P003.0978;12772 P003.1003;12951 P003.0979;13581 P003.0\
    989;13784 P003.0980;13595 P003.0994;13798 P003.0981;14020 P003.0990;14296 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05850 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (463999) 67108864, degreeTerms% "05850 1;0585\
    6 -1;16471 -1;17243 -1;18518 -1;19340 -1;18526 -1;19347 -1;22584 -1;23174 -1;22330 -1;2433\
    9 -1;26166 -1;26856 -1;26183 -1;26865 -1;30340 -1;30794 -1;24278 -1;24344 -1;26739 -1;2687\
    1 -1;26740 -1;26872 -1;30758 -1;30800 -1;31336 -1;31370 -1;31450 -1;31505 -1;31456 -1;3151\
    0 -1;31579 -1;31621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05856 R003.1128;16471 R003.1129;17243 R003.1130;18518 R003.1131;19340 R003.1132;18526 R003.113\
    3;19347 R003.1134;22584 R003.1135;23174 R003.1136;22330 R003.1137;24339 R003.1138;26166 R003.1\
    139;26856 R003.1140;26183 R003.1141;26865 R003.1142;30340 R003.1143;30794 R003.1144;24278 R003\
    .1145;24344 R003.1146;26739 R003.1147;26871 R003.1148;26740 R003.1149;26872 R003.1150;30758 R0\
    03.1151;30800 R003.1152;31336 R003.1153;31370 R003.1154;31450 R003.1155;31505 R003.1156;31456 \
    R003.1157;31510 R003.1158;31579 R003.1159;31621 R003.1160"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05850 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-508671) 8388608, degreeTerms% "05850 1;0585\
    5 -1;16475 -1;17243 -1;18537 -1;19340 -1;18538 -1;19347 -1;22595 -1;23174 -1;24271 -1;2433\
    9 -1;26724 -1;26856 -1;26733 -1;26865 -1;30754 -1;30794 -1;22344 -1;24344 -1;26189 -1;2687\
    1 -1;26191 -1;26872 -1;30345 -1;30800 -1;31339 -1;31370 -1;31459 -1;31505 -1;31460 -1;3151\
    0 -1;31582 -1;31621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05855 R003.1128;16475 R003.1161;17243 R003.1130;18537 R003.1162;19340 R003.1132;18538 R003.116\
    3;19347 R003.1134;22595 R003.1164;23174 R003.1136;24271 R003.1165;24339 R003.1138;26724 R003.1\
    166;26856 R003.1140;26733 R003.1167;26865 R003.1142;30754 R003.1168;30794 R003.1144;22344 R003\
    .1169;24344 R003.1146;26189 R003.1170;26871 R003.1148;26191 R003.1171;26872 R003.1150;30345 R0\
    03.1172;30800 R003.1152;31339 R003.1173;31370 R003.1154;31459 R003.1174;31505 R003.1156;31460 \
    R003.1175;31510 R003.1158;31582 R003.1176;31621 R003.1160"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05850 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (2478567) 67108864, degreeTerms% "05850 1;05854 -\
    1;17949 -1;18518 -1;18537 -1;19340 -1;22488 -1;22584 -1;22595 -1;23174 -1;25988 -1;26166 -1;26\
    724 -1;26856 -1;30307 -1;30340 -1;30754 -1;30794 -1;26000 -1;26739 -1;26189 -1;26871 -1;30310 \
    -1;30758 -1;30345 -1;30800 -1;31396 -1;31450 -1;31459 -1;31505 -1;31535 -1;31579 -1;31582 -1;3\
    1621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05854 R003.1128;17949 R003.1177;18518 R003.1131;18537 R003.1162;19340 R003.1132;22488 R003.117\
    8;22584 R003.1135;22595 R003.1164;23174 R003.1136;25988 R003.1179;26166 R003.1139;26724 R003.1\
    166;26856 R003.1140;30307 R003.1180;30340 R003.1143;30754 R003.1168;30794 R003.1144;26000 R003\
    .1181;26739 R003.1147;26189 R003.1170;26871 R003.1148;30310 R003.1182;30758 R003.1151;30345 R0\
    03.1172;30800 R003.1152;31396 R003.1183;31450 R003.1155;31459 R003.1174;31505 R003.1156;31535 \
    R003.1184;31579 R003.1159;31582 R003.1176;31621 R003.1160"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05850 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-5014093) 67108864, degreeTerms% "05850 1;0\
    5853 -1;17960 -1;18526 -1;18538 -1;19347 -1;22488 -1;22584 -1;22595 -1;23174 -1;25996 -1;2\
    6183 -1;26733 -1;26865 -1;30307 -1;30340 -1;30754 -1;30794 -1;26004 -1;26740 -1;26191 -1;2\
    6872 -1;30310 -1;30758 -1;30345 -1;30800 -1;31401 -1;31456 -1;31460 -1;31510 -1;31535 -1;3\
    1579 -1;31582 -1;31621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05853 R003.1128;17960 R003.1185;18526 R003.1133;18538 R003.1163;19347 R003.1134;22488 R003.117\
    8;22584 R003.1135;22595 R003.1164;23174 R003.1136;25996 R003.1186;26183 R003.1141;26733 R003.1\
    167;26865 R003.1142;30307 R003.1180;30340 R003.1143;30754 R003.1168;30794 R003.1144;26004 R003\
    .1187;26740 R003.1149;26191 R003.1171;26872 R003.1150;30310 R003.1182;30758 R003.1151;30345 R0\
    03.1172;30800 R003.1152;31401 R003.1188;31456 R003.1157;31460 R003.1175;31510 R003.1158;31535 \
    R003.1184;31579 R003.1159;31582 R003.1176;31621 R003.1160"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05850 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-282565) 16777216, degreeTerms% "05850 1;05\
    852 -1;21906 -1;22330 -1;24271 -1;24339 -1;25988 -1;26166 -1;26724 -1;26856 -1;25996 -1;26\
    183 -1;26733 -1;26865 -1;30307 -1;30340 -1;30754 -1;30794 -1;31304 -1;31336 -1;31339 -1;31\
    370 -1;31396 -1;31450 -1;31459 -1;31505 -1;31401 -1;31456 -1;31460 -1;31510 -1;31535 -1;31\
    579 -1;31582 -1;31621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05852 R003.1128;21906 R003.1189;22330 R003.1137;24271 R003.1165;24339 R003.1138;25988 R003.117\
    9;26166 R003.1139;26724 R003.1166;26856 R003.1140;25996 R003.1186;26183 R003.1141;26733 R003.1\
    167;26865 R003.1142;30307 R003.1180;30340 R003.1143;30754 R003.1168;30794 R003.1144;31304 R003\
    .1190;31336 R003.1153;31339 R003.1173;31370 R003.1154;31396 R003.1183;31450 R003.1155;31459 R0\
    03.1174;31505 R003.1156;31401 R003.1188;31456 R003.1157;31460 R003.1175;31510 R003.1158;31535 \
    R003.1184;31579 R003.1159;31582 R003.1176;31621 R003.1160"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05850 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-703677) 16777216, degreeTerms% "05850 1;05\
    851 -1;21914 -1;24278 -1;22344 -1;24344 -1;26000 -1;26739 -1;26189 -1;26871 -1;26004 -1;26\
    740 -1;26191 -1;26872 -1;30310 -1;30758 -1;30345 -1;30800 -1;31304 -1;31336 -1;31339 -1;31\
    370 -1;31396 -1;31450 -1;31459 -1;31505 -1;31401 -1;31456 -1;31460 -1;31510 -1;31535 -1;31\
    579 -1;31582 -1;31621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05851 R003.1128;21914 R003.1191;24278 R003.1145;22344 R003.1169;24344 R003.1146;26000 R003.118\
    1;26739 R003.1147;26189 R003.1170;26871 R003.1148;26004 R003.1187;26740 R003.1149;26191 R003.1\
    171;26872 R003.1150;30310 R003.1182;30758 R003.1151;30345 R003.1172;30800 R003.1152;31304 R003\
    .1190;31336 R003.1153;31339 R003.1173;31370 R003.1154;31396 R003.1183;31450 R003.1155;31459 R0\
    03.1174;31505 R003.1156;31401 R003.1188;31456 R003.1157;31460 R003.1175;31510 R003.1158;31535 \
    R003.1184;31579 R003.1159;31582 R003.1176;31621 R003.1160"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00545 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-25315) 8388608, degreeTerms% "00545 1;0054\
    8 -1;02103 -1;03216 -1;02811 -1;03552 -1;02868 -1;03565 -1;03293 -1;03669 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00548 P001.0478;02103 P002.0780;02811 P002.0777;02868 P002.0770;03293 P002.0771;03216 P002.078\
    1;03552 P002.0779;03565 P002.0774;03669 P002.0775"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00545 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-263673) 33554432, degreeTerms% "00545 1;00546 \
    -1;02235 -1;03216 -1;02847 -1;03552 -1;02889 -1;03565 -1;03311 -1;03669 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00546 P001.0478;02235 P002.0814;02847 P002.0778;02889 P002.0772;03311 P003.1007;03216 P002.078\
    1;03552 P002.0779;03565 P002.0774;03669 P002.0775"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00545 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (113289) 16777216, degreeTerms% "00545 1;00564 -\
    1;01470 -1;02811 -1;02847 -1;03552 -1;01764 -1;03293 -1;03311 -1;03669 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00564 P001.0478;01470 P002.0776;01764 P002.0909;02811 P002.0777;03293 P002.0771;02847 P002.077\
    8;03311 P003.1007;03552 P002.0779;03669 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06368


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00545 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1874903) 67108864, degreeTerms% "00545 1;00554 \
    -1;01507 -1;02868 -1;02889 -1;03565 -1;01764 -1;03293 -1;03311 -1;03669 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00554 P001.0478;01507 P002.0768;01764 P002.0909;02868 P002.0770;03293 P002.0771;02889 P002.077\
    2;03311 P003.1007;03565 P002.0774;03669 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02221 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (49703) 4194304, degreeTerms% "02221 1;02223 -1;0\
    5863 -1;06791 -1;08814 -1;09308 -1;08856 -1;09335 -1;12092 -1;12212 -1;12795 -1;13021 -1;1360\
    8 -1;13811 -1;13613 -1;13816 -1;14033 -1;14309 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02223 P003.0966;05863 P003.1006;06791 P003.0971;08814 P003.0985;09308 P003.0972;08856 P003.099\
    2;09335 P003.0973;12092 P003.0986;12212 P003.0974;12795 P003.1003;13021 P003.0979;13608 P003.1\
    010;13811 P003.1008;13613 P003.1011;13816 P003.1009;14033 P003.0990;14309 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02221 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (72277) 16777216, degreeTerms% "02221 1;02235 -1;\
    04627 -1;06791 -1;06595 -1;09308 -1;06609 -1;09335 -1;09043 -1;12212 -1;12430 -1;13021 -1;1260\
    8 -1;13811 -1;12622 -1;13816 -1;13402 -1;14309 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02235 P003.0966;04627 P003.0967;06595 P003.0968;06609 P003.0969;09043 P003.0970;06791 P003.097\
    1;09308 P003.0972;09335 P003.0973;12212 P003.0974;12430 P003.0975;12608 P003.0976;12622 P003.1\
    002;13402 P003.0978;13021 P003.0979;13811 P003.1008;13816 P003.1009;14309 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02221 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1535) 33554432, degreeTerms% "02221 1;02230 -1;\
    05272 -1;08814 -1;06595 -1;09308 -1;07487 -1;12092 -1;09043 -1;12212 -1;09821 -1;13608 -1;1260\
    8 -1;13811 -1;10984 -1;14033 -1;13402 -1;14309 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02230 P003.0966;05272 P003.0983;06595 P003.0968;07487 P003.0984;09043 P003.0970;08814 P003.098\
    5;09308 P003.0972;12092 P003.0986;12212 P003.0974;09821 P003.0987;12608 P003.0976;10984 P003.0\
    988;13402 P003.0978;13608 P003.1010;13811 P003.1008;14033 P003.0990;14309 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02221 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2461549) 67108864, degreeTerms% "02221 1;02226 \
    -1;05300 -1;08856 -1;06609 -1;09335 -1;07487 -1;12092 -1;09043 -1;12212 -1;09835 -1;13613 -1;1\
    2622 -1;13816 -1;10984 -1;14033 -1;13402 -1;14309 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02226 P003.0966;05300 P003.0991;06609 P003.0969;07487 P003.0984;09043 P003.0970;08856 P003.099\
    2;09335 P003.0973;12092 P003.0986;12212 P003.0974;09835 P003.0993;12622 P003.1002;10984 P003.0\
    988;13402 P003.0978;13613 P003.1011;13816 P003.1009;14033 P003.0990;14309 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02221 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-246439) 33554432, degreeTerms% "02221 1;02222 -\
    1;08611 -1;12795 -1;12430 -1;13021 -1;09821 -1;13608 -1;12608 -1;13811 -1;09835 -1;13613 -1;12\
    622 -1;13816 -1;10984 -1;14033 -1;13402 -1;14309 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02222 P003.0966;08611 P003.0997;12430 P003.0975;09821 P003.0987;12608 P003.0976;09835 P003.099\
    3;12622 P003.1002;10984 P003.0988;13402 P003.0978;12795 P003.1003;13021 P003.0979;13608 P003.1\
    010;13811 P003.1008;13613 P003.1011;13816 P003.1009;14033 P003.0990;14309 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02089 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1044417) 67108864, degreeTerms% "02089 1;02103 \
    -1;04580 -1;06708 -1;06434 -1;09207 -1;06483 -1;09248 -1;08937 -1;12157 -1;12391 -1;12926 -1;1\
    2594 -1;13711 -1;12615 -1;13758 -1;13395 -1;14263 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02103 P003.0966;04580 P003.0967;06434 P003.0968;06483 P003.0969;08937 P003.0970;06708 P003.097\
    1;09207 P003.0972;09248 P003.0973;12157 P003.0974;12391 P003.0975;12594 P003.0976;12615 P003.1\
    002;13395 P003.0978;12926 P003.0979;13711 P003.0980;13758 P003.0981;14263 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02089 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-411965) 16777216, degreeTerms% "02089 1;02091 -\
    1;05862 -1;06708 -1;08688 -1;09207 -1;08737 -1;09248 -1;12038 -1;12157 -1;12793 -1;12926 -1;13\
    508 -1;13711 -1;13555 -1;13758 -1;13987 -1;14263 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02091 P003.0966;05862 P003.0995;06708 P003.0971;08688 P003.0985;09207 P003.0972;08737 P003.099\
    2;09248 P003.0973;12038 R003.1126;12157 P003.0974;12793 P003.0996;12926 P003.0979;13508 P003.0\
    989;13711 P003.0980;13555 P003.0994;13758 P003.0981;13987 P003.0990;14263 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02089 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-455225) 33554432, degreeTerms% "02089 1;02098 -\
    1;05223 -1;06434 -1;08688 -1;09207 -1;07480 -1;08937 -1;12038 -1;12157 -1;09807 -1;12594 -1;13\
    508 -1;13711 -1;10977 -1;13395 -1;13987 -1;14263 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02098 P003.0966;05223 P003.0983;06434 P003.0968;07480 R003.1127;08937 P003.0970;08688 P003.098\
    5;09207 P003.0972;12038 R003.1126;12157 P003.0974;09807 P003.0987;12594 P003.0976;10977 P003.0\
    988;13395 P003.0978;13508 P003.0989;13711 P003.0980;13987 P003.0990;14263 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02089 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1081107) 67108864, degreeTerms% "02089 1;02094 \
    -1;05286 -1;06483 -1;08737 -1;09248 -1;07480 -1;08937 -1;12038 -1;12157 -1;09828 -1;12615 -1;1\
    3555 -1;13758 -1;10977 -1;13395 -1;13987 -1;14263 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02094 P003.0966;05286 P003.0991;06483 P003.0969;07480 R003.1127;08937 P003.0970;08737 P003.099\
    2;09248 P003.0973;12038 R003.1126;12157 P003.0974;09828 P003.0993;12615 P003.1002;10977 P003.0\
    988;13395 P003.0978;13555 P003.0994;13758 P003.0981;13987 P003.0990;14263 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02089 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-261029) 16777216, degreeTerms% "02089 1;02090 \
    -1;08604 -1;12391 -1;12793 -1;12926 -1;09807 -1;12594 -1;13508 -1;13711 -1;09828 -1;12615 -1;1\
    3555 -1;13758 -1;10977 -1;13395 -1;13987 -1;14263 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02090 P003.0966;08604 P003.0997;12391 P003.0975;09807 P003.0987;12594 P003.0976;09828 P003.099\
    3;12615 P003.1002;10977 P003.0988;13395 P003.0978;12793 P003.0996;12926 P003.0979;13508 P003.0\
    989;13711 P003.0980;13555 P003.0994;13758 P003.0981;13987 P003.0990;14263 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05857 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-89395) 67108864, degreeTerms% "05857 1;05863 -\
    1;16472 -1;17244 -1;18519 -1;19341 -1;18527 -1;19348 -1;22585 -1;23175 -1;22334 -1;24341 -1;26\
    169 -1;26859 -1;26186 -1;26868 -1;30341 -1;30795 -1;24289 -1;24357 -1;26757 -1;26889 -1;26762 \
    -1;26894 -1;30771 -1;30823 -1;31337 -1;31371 -1;31451 -1;31506 -1;31457 -1;31511 -1;31580 -1;3\
    1622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05863 R003.1128;16472 R003.1129;17244 R003.1130;18519 R003.1131;19341 R003.1132;18527 R003.113\
    3;19348 R003.1134;22585 R003.1135;23175 R003.1136;22334 R003.1137;24341 R003.1138;26169 R003.1\
    139;26859 R003.1140;26186 R003.1141;26868 R003.1142;30341 R003.1143;30795 R003.1144;24289 R003\
    .1145;24357 R003.1146;26757 R003.1147;26889 R003.1148;26762 R003.1149;26894 R003.1150;30771 R0\
    03.1151;30823 R003.1152;31337 R003.1153;31371 R003.1154;31451 R003.1155;31506 R003.1156;31457 \
    R003.1157;31511 R003.1158;31580 R003.1159;31622 R003.1160"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05857 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-148011) 16777216, degreeTerms% "05857 1;05\
    862 -1;16481 -1;17244 -1;18545 -1;19341 -1;18549 -1;19348 -1;22602 -1;23175 -1;24275 -1;24\
    341 -1;26727 -1;26859 -1;26736 -1;26868 -1;30755 -1;30795 -1;22355 -1;24357 -1;26199 -1;26\
    889 -1;26208 -1;26894 -1;30362 -1;30823 -1;31345 -1;31371 -1;31466 -1;31506 -1;31469 -1;31\
    511 -1;31588 -1;31622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05862 R003.1128;16481 R003.1161;17244 R003.1130;18545 R003.1162;19341 R003.1132;18549 R003.116\
    3;19348 R003.1134;22602 R003.1164;23175 R003.1136;24275 R003.1165;24341 R003.1138;26727 R003.1\
    166;26859 R003.1140;26736 R003.1167;26868 R003.1142;30755 R003.1168;30795 R003.1144;22355 R003\
    .1169;24357 R003.1146;26199 R003.1170;26889 R003.1148;26208 R003.1171;26894 R003.1150;30362 R0\
    03.1172;30823 R003.1152;31345 R003.1173;31371 R003.1154;31466 R003.1174;31506 R003.1156;31469 \
    R003.1175;31511 R003.1158;31588 R003.1176;31622 R003.1160"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05857 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-365265) 33554432, degreeTerms% "05857 1;05\
    861 -1;17944 -1;18519 -1;18545 -1;19341 -1;22489 -1;22585 -1;22602 -1;23175 -1;25987 -1;26\
    169 -1;26727 -1;26859 -1;30308 -1;30341 -1;30755 -1;30795 -1;26008 -1;26757 -1;26199 -1;26\
    889 -1;30319 -1;30771 -1;30362 -1;30823 -1;31397 -1;31451 -1;31466 -1;31506 -1;31536 -1;31\
    580 -1;31588 -1;31622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05861 R003.1128;17944 R003.1177;18519 R003.1131;18545 R003.1162;19341 R003.1132;22489 R003.117\
    8;22585 R003.1135;22602 R003.1164;23175 R003.1136;25987 R003.1179;26169 R003.1139;26727 R003.1\
    166;26859 R003.1140;30308 R003.1180;30341 R003.1143;30755 R003.1168;30795 R003.1144;26008 R003\
    .1181;26757 R003.1147;26199 R003.1170;26889 R003.1148;30319 R003.1182;30771 R003.1151;30362 R0\
    03.1172;30823 R003.1152;31397 R003.1183;31451 R003.1155;31466 R003.1174;31506 R003.1156;31536 \
    R003.1184;31580 R003.1159;31588 R003.1176;31622 R003.1160"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05857 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-50533) 4194304, degreeTerms% "05857 1;0586\
    0 -1;17952 -1;18527 -1;18549 -1;19348 -1;22489 -1;22585 -1;22602 -1;23175 -1;25995 -1;2618\
    6 -1;26736 -1;26868 -1;30308 -1;30341 -1;30755 -1;30795 -1;26019 -1;26762 -1;26208 -1;2689\
    4 -1;30319 -1;30771 -1;30362 -1;30823 -1;31402 -1;31457 -1;31469 -1;31511 -1;31536 -1;3158\
    0 -1;31588 -1;31622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05860 R003.1128;17952 R003.1185;18527 R003.1133;18549 R003.1163;19348 R003.1134;22489 R003.117\
    8;22585 R003.1135;22602 R003.1164;23175 R003.1136;25995 R003.1186;26186 R003.1141;26736 R003.1\
    167;26868 R003.1142;30308 R003.1180;30341 R003.1143;30755 R003.1168;30795 R003.1144;26019 R003\
    .1187;26762 R003.1149;26208 R003.1171;26894 R003.1150;30319 R003.1182;30771 R003.1151;30362 R0\
    03.1172;30823 R003.1152;31402 R003.1188;31457 R003.1157;31469 R003.1175;31511 R003.1158;31536 \
    R003.1184;31580 R003.1159;31588 R003.1176;31622 R003.1160"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05857 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-916037) 33554432, degreeTerms% "05857 1;05\
    859 -1;21910 -1;22334 -1;24275 -1;24341 -1;25987 -1;26169 -1;26727 -1;26859 -1;25995 -1;26\
    186 -1;26736 -1;26868 -1;30308 -1;30341 -1;30755 -1;30795 -1;31305 -1;31337 -1;31345 -1;31\
    371 -1;31397 -1;31451 -1;31466 -1;31506 -1;31402 -1;31457 -1;31469 -1;31511 -1;31536 -1;31\
    580 -1;31588 -1;31622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05859 R003.1128;21910 R003.1189;22334 R003.1137;24275 R003.1165;24341 R003.1138;25987 R003.117\
    9;26169 R003.1139;26727 R003.1166;26859 R003.1140;25995 R003.1186;26186 R003.1141;26736 R003.1\
    167;26868 R003.1142;30308 R003.1180;30341 R003.1143;30755 R003.1168;30795 R003.1144;31305 R003\
    .1190;31337 R003.1153;31345 R003.1173;31371 R003.1154;31397 R003.1183;31451 R003.1155;31466 R0\
    03.1174;31506 R003.1156;31402 R003.1188;31457 R003.1157;31469 R003.1175;31511 R003.1158;31536 \
    R003.1184;31580 R003.1159;31588 R003.1176;31622 R003.1160"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06384


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05857 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (237155) 67108864, degreeTerms% "05857 1;0585\
    8 -1;21925 -1;24289 -1;22355 -1;24357 -1;26008 -1;26757 -1;26199 -1;26889 -1;26019 -1;2676\
    2 -1;26208 -1;26894 -1;30319 -1;30771 -1;30362 -1;30823 -1;31305 -1;31337 -1;31345 -1;3137\
    1 -1;31397 -1;31451 -1;31466 -1;31506 -1;31402 -1;31457 -1;31469 -1;31511 -1;31536 -1;3158\
    0 -1;31588 -1;31622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05858 R003.1128;21925 R003.1191;24289 R003.1145;22355 R003.1169;24357 R003.1146;26008 R003.118\
    1;26757 R003.1147;26199 R003.1170;26889 R003.1148;26019 R003.1187;26762 R003.1149;26208 R003.1\
    171;26894 R003.1150;30319 R003.1182;30771 R003.1151;30362 R003.1172;30823 R003.1152;31305 R003\
    .1190;31337 R003.1153;31345 R003.1173;31371 R003.1154;31397 R003.1183;31451 R003.1155;31466 R0\
    03.1174;31506 R003.1156;31402 R003.1188;31457 R003.1157;31469 R003.1175;31511 R003.1158;31536 \
    R003.1184;31580 R003.1159;31588 R003.1176;31622 R003.1160"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02152 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4299475) 67108864, degreeTerms% "02152 1;02162 \
    -1;04599 -1;06745 -1;06553 -2;09275 -2;09004 -1;12183 -1;12337 -1;12932 -1;12712 -2;13772 -2;1\
    3445 -1;14284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02162 P003.0966;04599 P003.0967;06553 P003.0968;06553 P003.0969;09004 P003.0970;06745 P003.097\
    1;09275 P003.0972;09275 P003.0973;12183 P003.0974;12337 P003.0975;12712 P003.0999;12712 P003.0\
    977;13445 P003.1000;12932 P003.0979;13772 P003.0980;13772 P003.0981;14284 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02152 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-6432075) 67108864, degreeTerms% "02152 1;02154 \
    -1;05868 -1;06745 -1;08765 -2;09275 -2;12064 -1;12183 -1;12799 -1;12932 -1;13569 -2;13772 -2;1\
    4008 -1;14284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02154 P003.0966;05868 P003.0995;06745 P003.0971;08765 P003.0985;09275 P003.0972;08765 P003.099\
    2;09275 P003.0973;12064 R003.1126;12183 P003.0974;12799 P003.0996;12932 P003.0979;13569 P003.0\
    989;13772 P003.0980;13569 P003.0994;13772 P003.0981;14008 P003.0990;14284 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02152 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-184037) 67108864, degreeTerms% "02152 1;02157 -\
    1;05391 -1;06553 -1;08765 -1;09275 -1;07560 -1;09004 -1;12064 -1;12183 -1;10031 -1;12712 -1;13\
    569 -1;13772 -1;11066 -1;13445 -1;14008 -1;14284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02157 P003.1001;05391 P003.0983;06553 P003.0968;07560 R003.1127;09004 P003.0970;08765 P003.098\
    5;09275 P003.0972;12064 R003.1126;12183 P003.0974;10031 P003.0987;12712 P003.0999;11066 P003.0\
    988;13445 P003.1000;13569 P003.0989;13772 P003.0980;14008 P003.0990;14284 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-184037) 67108864, degreeTerms% "02152 1;02157 -\
    1;05391 -1;06553 -1;08765 -1;09275 -1;07560 -1;09004 -1;12064 -1;12183 -1;10031 -1;12712 -1;13\
    569 -1;13772 -1;11066 -1;13445 -1;14008 -1;14284 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02152 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1704811) 67108864, degreeTerms% "02152 1;02153 \
    -1;08540 -1;12337 -1;12799 -1;12932 -1;10031 -2;12712 -2;13569 -2;13772 -2;11066 -1;13445 -1;1\
    4008 -1;14284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02153 P003.0966;08540 P003.0997;12337 P003.0975;10031 P003.0987;12712 P003.0999;10031 P003.099\
    3;12712 P003.0977;11066 P003.0988;13445 P003.1000;12799 P003.0996;12932 P003.0979;13569 P003.0\
    989;13772 P003.0980;13569 P003.0994;13772 P003.0981;14008 P003.0990;14284 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05864 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-961521) 33554432, degreeTerms% "05864 1;05869 -\
    1;16473 -1;17250 -1;18536 -2;19350 -2;22594 -1;23177 -1;22341 -1;24342 -1;26188 -2;26869 -2;30\
    342 -1;30796 -1;24281 -1;24358 -1;26763 -2;26895 -2;30772 -1;30824 -1;31338 -1;31372 -1;31458 \
    -2;31512 -2;31581 -1;31623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05869 R003.1128;16473 R003.1129;17250 R003.1130;18536 R003.1131;19350 R003.1132;18536 R003.113\
    3;19350 R003.1134;22594 R003.1135;23177 R003.1136;22341 R003.1137;24342 R003.1138;26188 R003.1\
    139;26869 R003.1140;26188 R003.1141;26869 R003.1142;30342 R003.1143;30796 R003.1144;24281 R003\
    .1145;24358 R003.1146;26763 R003.1147;26895 R003.1148;26763 R003.1149;26895 R003.1150;30772 R0\
    03.1151;30824 R003.1152;31338 R003.1153;31372 R003.1154;31458 R003.1155;31512 R003.1156;31458 \
    R003.1157;31512 R003.1158;31581 R003.1159;31623 R003.1160"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05864 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-656579) 8388608, degreeTerms% "05864 1;0586\
    8 -1;16482 -1;17250 -1;18551 -2;19350 -2;22605 -1;23177 -1;24276 -1;24342 -1;26737 -2;2686\
    9 -2;30756 -1;30796 -1;22346 -1;24358 -1;26201 -2;26895 -2;30363 -1;30824 -1;31346 -1;3137\
    2 -1;31470 -2;31512 -2;31589 -1;31623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05868 R003.1128;16482 R003.1161;17250 R003.1130;18551 R003.1162;19350 R003.1132;18551 R003.116\
    3;19350 R003.1134;22605 R003.1164;23177 R003.1136;24276 R003.1165;24342 R003.1138;26737 R003.1\
    166;26869 R003.1140;26737 R003.1167;26869 R003.1142;30756 R003.1168;30796 R003.1144;22346 R003\
    .1169;24358 R003.1146;26201 R003.1170;26895 R003.1148;26201 R003.1171;26895 R003.1150;30363 R0\
    03.1172;30824 R003.1152;31346 R003.1173;31372 R003.1154;31470 R003.1174;31512 R003.1156;31470 \
    R003.1175;31512 R003.1158;31589 R003.1176;31623 R003.1160"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05864 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (390051) 67108864, degreeTerms% "05864 1;0586\
    7 -1;17961 -1;18536 -1;18551 -1;19350 -1;22492 -1;22594 -1;22605 -1;23177 -1;25999 -1;2618\
    8 -1;26737 -1;26869 -1;30309 -1;30342 -1;30756 -1;30796 -1;26021 -1;26763 -1;26201 -1;2689\
    5 -1;30320 -1;30772 -1;30363 -1;30824 -1;31403 -1;31458 -1;31470 -1;31512 -1;31537 -1;3158\
    1 -1;31589 -1;31623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05867 R003.1192;17961 R003.1177;18536 R003.1131;18551 R003.1162;19350 R003.1132;22492 R003.117\
    8;22594 R003.1135;22605 R003.1164;23177 R003.1136;25999 R003.1179;26188 R003.1139;26737 R003.1\
    166;26869 R003.1140;30309 R003.1180;30342 R003.1143;30756 R003.1168;30796 R003.1144;26021 R003\
    .1181;26763 R003.1147;26201 R003.1170;26895 R003.1148;30320 R003.1182;30772 R003.1151;30363 R0\
    03.1172;30824 R003.1152;31403 R003.1183;31458 R003.1155;31470 R003.1174;31512 R003.1156;31537 \
    R003.1184;31581 R003.1159;31589 R003.1176;31623 R003.1160"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (390051) 67108864, degreeTerms% "05864 1;0586\
    7 -1;17961 -1;18536 -1;18551 -1;19350 -1;22492 -1;22594 -1;22605 -1;23177 -1;25999 -1;2618\
    8 -1;26737 -1;26869 -1;30309 -1;30342 -1;30756 -1;30796 -1;26021 -1;26763 -1;26201 -1;2689\
    5 -1;30320 -1;30772 -1;30363 -1;30824 -1;31403 -1;31458 -1;31470 -1;31512 -1;31537 -1;3158\
    1 -1;31589 -1;31623 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05864 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2044699) 33554432, degreeTerms% "05864 1;0\
    5866 -1;21911 -1;22341 -1;24276 -1;24342 -1;25999 -2;26188 -2;26737 -2;26869 -2;30309 -1;3\
    0342 -1;30756 -1;30796 -1;31306 -1;31338 -1;31346 -1;31372 -1;31403 -2;31458 -2;31470 -2;3\
    1512 -2;31537 -1;31581 -1;31589 -1;31623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05866 R003.1128;21911 R003.1189;22341 R003.1137;24276 R003.1165;24342 R003.1138;25999 R003.117\
    9;26188 R003.1139;26737 R003.1166;26869 R003.1140;25999 R003.1186;26188 R003.1141;26737 R003.1\
    167;26869 R003.1142;30309 R003.1180;30342 R003.1143;30756 R003.1168;30796 R003.1144;31306 R003\
    .1190;31338 R003.1153;31346 R003.1173;31372 R003.1154;31403 R003.1183;31458 R003.1155;31470 R0\
    03.1174;31512 R003.1156;31403 R003.1188;31458 R003.1157;31470 R003.1175;31512 R003.1158;31537 \
    R003.1184;31581 R003.1159;31589 R003.1176;31623 R003.1160"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05864 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-464523) 67108864, degreeTerms% "05864 1;05865 \
    -1;21916 -1;24281 -1;22346 -1;24358 -1;26021 -2;26763 -2;26201 -2;26895 -2;30320 -1;30772 -1;3\
    0363 -1;30824 -1;31306 -1;31338 -1;31346 -1;31372 -1;31403 -2;31458 -2;31470 -2;31512 -2;3153\
    7 -1;31581 -1;31589 -1;31623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05865 R003.1128;21916 R003.1191;24281 R003.1145;22346 R003.1169;24358 R003.1146;26021 R003.118\
    1;26763 R003.1147;26201 R003.1170;26895 R003.1148;26021 R003.1187;26763 R003.1149;26201 R003.1\
    171;26895 R003.1150;30320 R003.1182;30772 R003.1151;30363 R003.1172;30824 R003.1152;31306 R003\
    .1190;31338 R003.1153;31346 R003.1173;31372 R003.1154;31403 R003.1183;31458 R003.1155;31470 R0\
    03.1174;31512 R003.1156;31403 R003.1188;31458 R003.1157;31470 R003.1175;31512 R003.1158;31537 \
    R003.1184;31581 R003.1159;31589 R003.1176;31623 R003.1160"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05870 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2671047) 67108864, degreeTerms% "05870 1;0\
    5873 -1;16476 -1;17251 -1;18539 -2;19351 -2;22596 -1;23178 -1;22342 -1;24345 -2;26190 -2;2\
    6873 -4;30346 -1;30801 -2;24277 -1;26741 -2;30759 -1;31340 -1;31373 -1;31461 -2;31513 -2;3\
    1583 -1;31624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05873 R003.1193;16476 R003.1129;17251 R003.1130;18539 R003.1131;19351 R003.1132;18539 R003.113\
    3;19351 R003.1134;22596 R003.1135;23178 R003.1136;22342 R003.1137;24345 R003.1138;26190 R003.1\
    139;26873 R003.1140;26190 R003.1141;26873 R003.1142;30346 R003.1143;30801 R003.1144;24277 R003\
    .1145;24345 R003.1146;26741 R003.1147;26873 R003.1148;26741 R003.1149;26873 R003.1150;30759 R0\
    03.1151;30801 R003.1152;31340 R003.1153;31373 R003.1154;31461 R003.1155;31513 R003.1156;31461 \
    R003.1157;31513 R003.1158;31583 R003.1159;31624 R003.1160"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05870 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2671047) 67108864, degreeTerms% "05870 1;0\
    5873 -1;16476 -1;17251 -1;18539 -2;19351 -2;22596 -1;23178 -1;24277 -1;24345 -2;26741 -2;2\
    6873 -4;30759 -1;30801 -2;22342 -1;26190 -2;30346 -1;31340 -1;31373 -1;31461 -2;31513 -2;3\
    1583 -1;31624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05873 R003.1193;16476 R003.1129;17251 R003.1130;18539 R003.1131;19351 R003.1132;18539 R003.113\
    3;19351 R003.1134;22596 R003.1135;23178 R003.1136;22342 R003.1137;24345 R003.1138;26190 R003.1\
    139;26873 R003.1140;26190 R003.1141;26873 R003.1142;30346 R003.1143;30801 R003.1144;24277 R003\
    .1145;24345 R003.1146;26741 R003.1147;26873 R003.1148;26741 R003.1149;26873 R003.1150;30759 R0\
    03.1151;30801 R003.1152;31340 R003.1153;31373 R003.1154;31461 R003.1155;31513 R003.1156;31461 \
    R003.1157;31513 R003.1158;31583 R003.1159;31624 R003.1160"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05870 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-4221325) 67108864, degreeTerms% "05870 1;0\
    5872 -1;17962 -1;18539 -2;19351 -1;22493 -1;22596 -2;23178 -1;26003 -2;26190 -2;26741 -2;2\
    6873 -2;30311 -2;30346 -2;30759 -2;30801 -2;31404 -1;31461 -2;31513 -1;31538 -1;31583 -2;3\
    1624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05872 R003.1194;17962 R003.1177;18539 R003.1131;18539 R003.1162;19351 R003.1132;22493 R003.117\
    8;22596 R003.1135;22596 R003.1164;23178 R003.1136;26003 R003.1179;26190 R003.1139;26741 R003.1\
    166;26873 R003.1140;30311 R003.1180;30346 R003.1143;30759 R003.1168;30801 R003.1144;26003 R003\
    .1181;26741 R003.1147;26190 R003.1170;26873 R003.1148;30311 R003.1182;30759 R003.1151;30346 R0\
    03.1172;30801 R003.1152;31404 R003.1183;31461 R003.1155;31461 R003.1174;31513 R003.1156;31538 \
    R003.1184;31583 R003.1159;31583 R003.1176;31624 R003.1160"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-4221325) 67108864, degreeTerms% "05870 1;0\
    5872 -1;17962 -1;18539 -2;19351 -1;22493 -1;22596 -2;23178 -1;26003 -2;26190 -2;26741 -2;2\
    6873 -2;30311 -2;30346 -2;30759 -2;30801 -2;31404 -1;31461 -2;31513 -1;31538 -1;31583 -2;3\
    1624 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows06384
end
end
