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
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R002
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R003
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
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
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
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P000
public import LeanPool.ErdosNesetril.Replay.Keys.P027

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0088 -/
section
/- ENReplay.Batches.Degree.B0088 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows05632


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02155 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-281237) 16777216, degreeTerms% "02155 1;02157 -\
    1;05867 -1;08766 -1;06744 -1;09276 -1;08764 -1;12065 -1;09274 -1;12184 -1;12798 -1;13570 -1;12\
    931 -1;13773 -1;13568 -1;14009 -1;13771 -1;14285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02157 P003.0966;05867 P003.0995;06744 P003.0971;08764 P003.0985;09274 R003.1014;08766 P003.099\
    2;09276 P003.0973;12065 P003.0986;12184 R003.1013;12798 P003.0996;12931 P003.0979;13568 P003.0\
    989;13771 P003.0980;13570 P003.0994;13773 P003.0981;14009 P003.0990;14285 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02155 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4008229) 67108864, degreeTerms% "02155 1;02156 \
    -1;08542 -1;10036 -1;12338 -1;12714 -1;10035 -1;11070 -1;12713 -1;13446 -1;12798 -1;13570 -1;1\
    2931 -1;13773 -1;13568 -1;14009 -1;13771 -1;14285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02156 P003.0966;08542 P003.0997;12338 P003.0975;10035 P003.0987;12713 P003.0999;10036 P003.099\
    3;12714 P003.0977;11070 P003.0988;13446 P003.1000;12798 P003.0996;12931 P003.0979;13568 P003.0\
    989;13771 P003.0980;13570 P003.0994;13773 P003.0981;14009 P003.0990;14285 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05388 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-811011) 16777216, degreeTerms% "05388 1;05394 -\
    1;16330 -1;17011 -1;17110 -1;18606 -1;18194 -1;18916 -1;22021 -1;22647 -1;18340 -1;22323 -1;19\
    257 -1;22883 -1;25722 -1;25954 -1;26281 -1;26980 -1;24190 -1;24252 -1;24853 -1;26476 -1;26561 \
    -1;26682 -1;28253 -1;29000 -1;27609 -1;28432 -1;27933 -1;29080 -1;29200 -1;29344 -1;29488 -1;2\
    9657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05394 R002.0936;16330 R002.0937;17011 R002.0938;17110 R002.0939;18606 R002.0940;18194 R002.094\
    1;18916 R002.0942;22021 R002.0943;22647 R002.0944;18340 R002.0945;22323 R002.0946;19257 R002.0\
    947;22883 R002.0948;25722 R002.0949;25954 R002.0950;26281 R002.0951;26980 R002.0952;24190 R002\
    .0953;24252 R002.0954;24853 R002.0955;26476 R002.0956;26561 R002.0957;26682 R002.0958;28253 R0\
    02.0959;29000 R003.0960;27609 R003.0961;28432 R003.0962;27933 R003.0963;29080 R003.1015;29200 \
    R003.0965;29344 R003.0966;29488 R003.0967;29657 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05388 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-268601) 16777216, degreeTerms% "05388 1;05393 -\
    1;16450 -1;17011 -1;18425 -1;18606 -1;18491 -1;18916 -1;22569 -1;22647 -1;22141 -1;22323 -1;22\
    806 -1;22883 -1;25910 -1;25954 -1;26902 -1;26980 -1;22250 -1;24252 -1;25810 -1;26476 -1;26133 \
    -1;26682 -1;28954 -1;29000 -1;28366 -1;28432 -1;29037 -1;29080 -1;29266 -1;29344 -1;29566 -1;2\
    9657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05393 R002.0936;16450 R003.0969;17011 R002.0938;18425 R003.1002;18606 R002.0940;18491 R003.097\
    1;18916 R002.0942;22569 R003.1003;22647 R002.0944;22141 R003.0973;22323 R002.0946;22806 R003.0\
    974;22883 R002.0948;25910 R003.0975;25954 R002.0950;26902 R003.0976;26980 R002.0952;22250 R003\
    .0977;24252 R002.0954;25810 R003.0978;26476 R002.0956;26133 R003.0979;26682 R002.0958;28954 R0\
    03.0980;29000 R003.0960;28366 R003.0981;28432 R003.0962;29037 R003.1016;29080 R003.1015;29266 \
    R003.0983;29344 R003.0966;29566 R003.0984;29657 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05388 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-8365935) 67108864, degreeTerms% "05388 1;05\
    392 -1;16895 -1;17110 -1;18425 -1;18606 -1;21893 -1;22021 -1;22569 -1;22647 -1;19095 -1;19\
    257 -1;22806 -1;22883 -1;26215 -1;26281 -1;26902 -1;26980 -1;24672 -1;24853 -1;25810 -1;26\
    476 -1;28187 -1;28253 -1;28954 -1;29000 -1;27867 -1;27933 -1;29037 -1;29080 -1;29410 -1;29\
    488 -1;29566 -1;29657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05392 R002.0936;16895 R003.0985;17110 R002.0939;18425 R003.1002;18606 R002.0940;21893 R003.098\
    6;22021 R002.0943;22569 R003.1003;22647 R002.0944;19095 R003.0987;19257 R002.0947;22806 R003.0\
    974;22883 R002.0948;26215 R003.0988;26281 R002.0951;26902 R003.0976;26980 R002.0952;24672 R003\
    .0989;24853 R002.0955;25810 R003.0978;26476 R002.0956;28187 R003.0990;28253 R002.0959;28954 R0\
    03.0980;29000 R003.0960;27867 R003.0991;27933 R003.0963;29037 R003.1016;29080 R003.1015;29410 \
    R003.0992;29488 R003.0967;29566 R003.0984;29657 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05388 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-521485) 8388608, degreeTerms% "05388 1;0539\
    1 -1;17961 -1;18194 -1;18491 -1;18916 -1;21893 -1;22021 -1;22569 -1;22647 -1;25691 -1;2572\
    2 -1;25910 -1;25954 -1;26215 -1;26281 -1;26902 -1;26980 -1;25999 -1;26561 -1;26133 -1;2668\
    2 -1;28187 -1;28253 -1;28954 -1;29000 -1;29134 -1;29200 -1;29266 -1;29344 -1;29410 -1;2948\
    8 -1;29566 -1;29657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05391 R002.0936;17961 R003.0993;18194 R002.0941;18491 R003.0971;18916 R002.0942;21893 R003.098\
    6;22021 R002.0943;22569 R003.1003;22647 R002.0944;25691 R003.0994;25722 R002.0949;25910 R003.0\
    975;25954 R002.0950;26215 R003.0988;26281 R002.0951;26902 R003.0976;26980 R002.0952;25999 R003\
    .0995;26561 R002.0957;26133 R003.0979;26682 R002.0958;28187 R003.0990;28253 R002.0959;28954 R0\
    03.0980;29000 R003.0960;29134 R003.0996;29200 R003.0965;29266 R003.0983;29344 R003.0966;29410 \
    R003.0992;29488 R003.0967;29566 R003.0984;29657 R003.0968"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05388 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3437173) 67108864, degreeTerms% "05388 1;05\
    390 -1;18145 -1;18340 -1;22141 -1;22323 -1;19095 -1;19257 -1;22806 -1;22883 -1;25691 -1;25\
    722 -1;25910 -1;25954 -1;26215 -1;26281 -1;26902 -1;26980 -1;27554 -1;27609 -1;28366 -1;28\
    432 -1;27867 -1;27933 -1;29037 -1;29080 -1;29134 -1;29200 -1;29266 -1;29344 -1;29410 -1;29\
    488 -1;29566 -1;29657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05390 R002.0936;18145 R003.0997;18340 R002.0945;22141 R003.0973;22323 R002.0946;19095 R003.098\
    7;19257 R002.0947;22806 R003.0974;22883 R002.0948;25691 R003.0994;25722 R002.0949;25910 R003.0\
    975;25954 R002.0950;26215 R003.0988;26281 R002.0951;26902 R003.0976;26980 R002.0952;27554 R003\
    .0998;27609 R003.0961;28366 R003.0981;28432 R003.0962;27867 R003.0991;27933 R003.0963;29037 R0\
    03.1016;29080 R003.1015;29134 R003.0996;29200 R003.0965;29266 R003.0983;29344 R003.0966;29410 \
    R003.0992;29488 R003.0967;29566 R003.0984;29657 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05388 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (44333) 67108864, degreeTerms% "05388 1;0538\
    9 -1;21837 -1;24190 -1;22250 -1;24252 -1;24672 -1;24853 -1;25810 -1;26476 -1;25999 -1;2656\
    1 -1;26133 -1;26682 -1;28187 -1;28253 -1;28954 -1;29000 -1;27554 -1;27609 -1;28366 -1;2843\
    2 -1;27867 -1;27933 -1;29037 -1;29080 -1;29134 -1;29200 -1;29266 -1;29344 -1;29410 -1;2948\
    8 -1;29566 -1;29657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05389 R002.0936;21837 R003.0999;24190 R002.0953;22250 R003.0977;24252 R002.0954;24672 R003.098\
    9;24853 R002.0955;25810 R003.0978;26476 R002.0956;25999 R003.0995;26561 R002.0957;26133 R003.0\
    979;26682 R002.0958;28187 R003.0990;28253 R002.0959;28954 R003.0980;29000 R003.0960;27554 R003\
    .0998;27609 R003.0961;28366 R003.0981;28432 R003.0962;27867 R003.0991;27933 R003.0963;29037 R0\
    03.1016;29080 R003.1015;29134 R003.0996;29200 R003.0965;29266 R003.0983;29344 R003.0966;29410 \
    R003.0992;29488 R003.0967;29566 R003.0984;29657 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02187 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-6103061) 67108864, degreeTerms% "02187 1;02190 \
    -1;05401 -1;06583 -1;07557 -1;09025 -1;08794 -1;09296 -1;12076 -1;12195 -1;10022 -1;12732 -1;1\
    1063 -1;13456 -1;13596 -1;13799 -1;14021 -1;14297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02190 P003.0966;05401 P003.0991;06583 P003.0969;07557 P003.0984;09025 P003.0970;08794 P003.099\
    2;09296 P003.0973;12076 P003.0986;12195 R003.1013;10022 P003.0993;12732 P003.0977;11063 P003.0\
    988;13456 P003.1000;13596 P003.0994;13799 P003.0981;14021 P003.0990;14297 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02187 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-185415) 33554432, degreeTerms% "02187 1;02199 -\
    1;04617 -1;06583 -1;06568 -1;09025 -1;06750 -1;09296 -1;09280 -1;12195 -1;12368 -1;12732 -1;12\
    726 -1;13456 -1;12949 -1;13799 -1;13783 -1;14297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02199 P003.0966;04617 P003.0967;06568 P003.0968;06583 P003.0969;09025 P003.0970;06750 P003.097\
    1;09280 R003.1014;09296 P003.0973;12195 R003.1013;12368 P003.0975;12726 P003.0999;12732 P003.0\
    977;13456 P003.1000;12949 P003.0979;13783 P003.0980;13799 P003.0981;14297 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02187 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-634363) 16777216, degreeTerms% "02187 1;02194 \
    -1;05329 -1;07557 -1;06568 -1;09025 -1;08771 -1;12076 -1;09280 -1;12195 -1;09972 -1;11063 -1;1\
    2726 -1;13456 -1;13580 -1;14021 -1;13783 -1;14297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02194 P003.0966;05329 P003.0983;06568 P003.0968;07557 P003.0984;09025 P003.0970;08771 P003.098\
    5;09280 R003.1014;12076 P003.0986;12195 R003.1013;09972 P003.0987;12726 P003.0999;11063 P003.0\
    988;13456 P003.1000;13580 P003.0989;13783 P003.0980;14021 P003.0990;14297 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02187 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1417659) 33554432, degreeTerms% "02187 1;0\
    2189 -1;05853 -1;08794 -1;06750 -1;09296 -1;08771 -1;12076 -1;09280 -1;12195 -1;12768 -1;1\
    3596 -1;12949 -1;13799 -1;13580 -1;14021 -1;13783 -1;14297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02189 P003.0966;05853 P003.1006;06750 P003.0971;08771 P003.0985;09280 R003.1014;08794 P003.099\
    2;09296 P003.0973;12076 P003.0986;12195 R003.1013;12768 P003.1003;12949 P003.0979;13580 P003.0\
    989;13783 P003.0980;13596 P003.0994;13799 P003.0981;14021 P003.0990;14297 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02187 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3381463) 67108864, degreeTerms% "02187 1;0\
    2188 -1;08567 -1;10022 -1;12368 -1;12732 -1;09972 -1;11063 -1;12726 -1;13456 -1;12768 -1;1\
    3596 -1;12949 -1;13799 -1;13580 -1;14021 -1;13783 -1;14297 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02188 P003.0966;08567 P003.0997;12368 P003.0975;09972 P003.0987;12726 P003.0999;10022 P003.099\
    3;12732 P003.0977;11063 P003.0988;13456 P003.1000;12768 P003.1003;12949 P003.0979;13580 P003.0\
    989;13783 P003.0980;13596 P003.0994;13799 P003.0981;14021 P003.0990;14297 P003.0982"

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
  DegreeReuse.fromVerified 4 ⟨695, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05395 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-531433) 8388608, degreeTerms% "05395 1;05401 -\
    1;16331 -1;17012 -1;17109 -1;18608 -1;18195 -1;18917 -1;22022 -1;22649 -1;18338 -1;22318 -1;19\
    256 -1;22880 -1;25724 -1;25956 -1;26280 -1;26981 -1;24194 -1;24255 -1;24851 -1;26480 -1;26568 \
    -1;26689 -1;28254 -1;29001 -1;27608 -1;28431 -1;27932 -1;29081 -1;29201 -1;29345 -1;29489 -1;2\
    9658 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05401 R002.0936;16331 R002.0937;17012 R002.0938;17109 R002.0939;18608 R002.0940;18195 R002.094\
    1;18917 R002.0942;22022 R002.0943;22649 R002.0944;18338 R002.0945;22318 R002.0946;19256 R002.0\
    947;22880 R002.0948;25724 R002.0949;25956 R002.0950;26280 R002.0951;26981 R002.0952;24194 R002\
    .0953;24255 R002.0954;24851 R002.0955;26480 R002.0956;26568 R002.0957;26689 R002.0958;28254 R0\
    02.0959;29001 R003.0960;27608 R003.0961;28431 R003.0962;27932 R003.0963;29081 R003.0964;29201 \
    R003.0965;29345 R003.0966;29489 R003.0967;29658 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05395 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1482541) 67108864, degreeTerms% "05395 1;05\
    400 -1;16455 -1;17012 -1;18427 -1;18608 -1;18495 -1;18917 -1;22571 -1;22649 -1;22139 -1;22\
    318 -1;22801 -1;22880 -1;25913 -1;25956 -1;26903 -1;26981 -1;22255 -1;24255 -1;25815 -1;26\
    480 -1;26138 -1;26689 -1;28955 -1;29001 -1;28365 -1;28431 -1;29038 -1;29081 -1;29267 -1;29\
    345 -1;29567 -1;29658 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05400 R002.0936;16455 R003.0969;17012 R002.0938;18427 R003.1002;18608 R002.0940;18495 R003.097\
    1;18917 R002.0942;22571 R003.1003;22649 R002.0944;22139 R003.0973;22318 R002.0946;22801 R003.0\
    974;22880 R002.0948;25913 R003.0975;25956 R002.0950;26903 R003.0976;26981 R002.0952;22255 R003\
    .0977;24255 R002.0954;25815 R003.0978;26480 R002.0956;26138 R003.0979;26689 R002.0958;28955 R0\
    03.0980;29001 R003.0960;28365 R003.0981;28431 R003.0962;29038 R003.0982;29081 R003.0964;29267 \
    R003.0983;29345 R003.0966;29567 R003.0984;29658 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05395 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1073795) 33554432, degreeTerms% "05395 1;0\
    5399 -1;16891 -1;17109 -1;18427 -1;18608 -1;21894 -1;22022 -1;22571 -1;22649 -1;19093 -1;1\
    9256 -1;22801 -1;22880 -1;26214 -1;26280 -1;26903 -1;26981 -1;24670 -1;24851 -1;25815 -1;2\
    6480 -1;28188 -1;28254 -1;28955 -1;29001 -1;27866 -1;27932 -1;29038 -1;29081 -1;29411 -1;2\
    9489 -1;29567 -1;29658 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05399 R002.0936;16891 R003.1010;17109 R002.0939;18427 R003.1002;18608 R002.0940;21894 R003.098\
    6;22022 R002.0943;22571 R003.1003;22649 R002.0944;19093 R003.0987;19256 R002.0947;22801 R003.0\
    974;22880 R002.0948;26214 R003.0988;26280 R002.0951;26903 R003.0976;26981 R002.0952;24670 R003\
    .1011;24851 R002.0955;25815 R003.0978;26480 R002.0956;28188 R003.0990;28254 R002.0959;28955 R0\
    03.0980;29001 R003.0960;27866 R003.0991;27932 R003.0963;29038 R003.0982;29081 R003.0964;29411 \
    R003.0992;29489 R003.0967;29567 R003.0984;29658 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05648


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05395 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (917241) 33554432, degreeTerms% "05395 1;0539\
    8 -1;17960 -1;18195 -1;18495 -1;18917 -1;21894 -1;22022 -1;22571 -1;22649 -1;25688 -1;2572\
    4 -1;25913 -1;25956 -1;26214 -1;26280 -1;26903 -1;26981 -1;26004 -1;26568 -1;26138 -1;2668\
    9 -1;28188 -1;28254 -1;28955 -1;29001 -1;29135 -1;29201 -1;29267 -1;29345 -1;29411 -1;2948\
    9 -1;29567 -1;29658 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05398 R002.0936;17960 R003.1008;18195 R002.0941;18495 R003.0971;18917 R002.0942;21894 R003.098\
    6;22022 R002.0943;22571 R003.1003;22649 R002.0944;25688 R003.1009;25724 R002.0949;25913 R003.0\
    975;25956 R002.0950;26214 R003.0988;26280 R002.0951;26903 R003.0976;26981 R002.0952;26004 R003\
    .0995;26568 R002.0957;26138 R003.0979;26689 R002.0958;28188 R003.0990;28254 R002.0959;28955 R0\
    03.0980;29001 R003.0960;29135 R003.0996;29201 R003.0965;29267 R003.0983;29345 R003.0966;29411 \
    R003.0992;29489 R003.0967;29567 R003.0984;29658 R003.0968"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05395 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4418819) 33554432, degreeTerms% "05395 1;05\
    397 -1;18148 -1;18338 -1;22139 -1;22318 -1;19093 -1;19256 -1;22801 -1;22880 -1;25688 -1;25\
    724 -1;25913 -1;25956 -1;26214 -1;26280 -1;26903 -1;26981 -1;27553 -1;27608 -1;28365 -1;28\
    431 -1;27866 -1;27932 -1;29038 -1;29081 -1;29135 -1;29201 -1;29267 -1;29345 -1;29411 -1;29\
    489 -1;29567 -1;29658 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05397 R002.0936;18148 R003.0997;18338 R002.0945;22139 R003.0973;22318 R002.0946;19093 R003.098\
    7;19256 R002.0947;22801 R003.0974;22880 R002.0948;25688 R003.1009;25724 R002.0949;25913 R003.0\
    975;25956 R002.0950;26214 R003.0988;26280 R002.0951;26903 R003.0976;26981 R002.0952;27553 R003\
    .0998;27608 R003.0961;28365 R003.0981;28431 R003.0962;27866 R003.0991;27932 R003.0963;29038 R0\
    03.0982;29081 R003.0964;29135 R003.0996;29201 R003.0965;29267 R003.0983;29345 R003.0966;29411 \
    R003.0992;29489 R003.0967;29567 R003.0984;29658 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05395 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-279101) 67108864, degreeTerms% "05395 1;05396 -\
    1;21842 -1;24194 -1;22255 -1;24255 -1;24670 -1;24851 -1;25815 -1;26480 -1;26004 -1;26568 -1;26\
    138 -1;26689 -1;28188 -1;28254 -1;28955 -1;29001 -1;27553 -1;27608 -1;28365 -1;28431 -1;27866 \
    -1;27932 -1;29038 -1;29081 -1;29135 -1;29201 -1;29267 -1;29345 -1;29411 -1;29489 -1;29567 -1;2\
    9658 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05396 R002.0936;21842 R003.0999;24194 R002.0953;22255 R003.0977;24255 R002.0954;24670 R003.101\
    1;24851 R002.0955;25815 R003.0978;26480 R002.0956;26004 R003.0995;26568 R002.0957;26138 R003.0\
    979;26689 R002.0958;28188 R003.0990;28254 R002.0959;28955 R003.0980;29001 R003.0960;27553 R003\
    .0998;27608 R003.0961;28365 R003.0981;28431 R003.0962;27866 R003.0991;27932 R003.0963;29038 R0\
    03.0982;29081 R003.0964;29135 R003.0996;29201 R003.0965;29267 R003.0983;29345 R003.0966;29411 \
    R003.0992;29489 R003.0967;29567 R003.0984;29658 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00586 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2451507) 33554432, degreeTerms% "00586 1;00592 \
    -1;01674 -1;03073 -1;01783 -1;03473 -1;03031 -1;03613 -1;03346 -1;03709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00592 P001.0478;01674 P002.0768;01783 P002.0909;03031 P002.0770;03346 P002.0771;03073 P002.077\
    2;03473 P003.1007;03613 P002.0774;03709 P002.0834"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00586 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2196213) 33554432, degreeTerms% "00586 1;00587 \
    -1;02257 -1;03073 -1;02937 -1;03473 -1;03101 -1;03613 -1;03525 -1;03709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00587 P001.0478;02257 P002.0814;02937 P002.0820;03073 P002.0772;03473 P003.1007;03101 P002.078\
    1;03525 P002.0835;03613 P002.0774;03709 P002.0834"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00586 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1205965) 67108864, degreeTerms% "00586 1;00602 \
    -1;01532 -1;01783 -1;02937 -1;03473 -1;02793 -1;03346 -1;03525 -1;03709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00602 P001.0478;01532 P002.0776;01783 P002.0909;02793 P002.0817;03346 P002.0771;02937 P002.082\
    0;03473 P003.1007;03525 P002.0835;03709 P002.0834"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00586 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2050005) 67108864, degreeTerms% "00586 1;00589 \
    -1;02036 -1;03031 -1;03101 -1;03613 -1;02793 -1;03346 -1;03525 -1;03709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00589 P001.0478;02036 P002.0780;02793 P002.0817;03031 P002.0770;03346 P002.0771;03101 P002.078\
    1;03525 P002.0835;03613 P002.0774;03709 P002.0834"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02245 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-17603) 4194304, degreeTerms% "02245 1;02248 -1;\
    05408 -1;06653 -1;07533 -1;09079 -1;08892 -1;09350 -1;12105 -1;12226 -1;10015 -1;12741 -1;1105\
    1 -1;13447 -1;13621 -1;13824 -1;14041 -1;14317 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02248 P003.0966;05408 P003.0991;06653 P003.0969;07533 P003.0984;09079 P003.0970;08892 P003.099\
    2;09350 P003.0973;12105 P003.0986;12226 R003.1013;10015 P003.0993;12741 P003.1002;11051 P003.0\
    988;13447 P003.0978;13621 P003.0994;13824 P003.0981;14041 P003.0990;14317 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02245 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-831019) 67108864, degreeTerms% "02245 1;02257 -\
    1;04634 -1;06653 -1;06617 -1;09079 -1;06769 -1;09350 -1;09300 -1;12226 -1;12437 -1;12741 -1;12\
    715 -1;13447 -1;13006 -1;13824 -1;13804 -1;14317 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02257 P003.0966;04634 P003.0967;06617 P003.0968;06653 P003.0969;09079 P003.0970;06769 P003.097\
    1;09300 R003.1014;09350 P003.0973;12226 R003.1013;12437 P003.0975;12715 P003.0976;12741 P003.1\
    002;13447 P003.0978;13006 P003.0979;13804 P003.0980;13824 P003.0981;14317 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02245 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-293523) 67108864, degreeTerms% "02245 1;02252 -\
    1;05308 -1;07533 -1;06617 -1;09079 -1;08806 -1;12105 -1;09300 -1;12226 -1;09951 -1;11051 -1;12\
    715 -1;13447 -1;13601 -1;14041 -1;13804 -1;14317 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02252 P003.0966;05308 P003.0983;06617 P003.0968;07533 P003.0984;09079 P003.0970;08806 P003.098\
    5;09300 R003.1014;12105 P003.0986;12226 R003.1013;09951 P003.0987;12715 P003.0976;11051 P003.0\
    988;13447 P003.0978;13601 P003.0989;13804 P003.0980;14041 P003.0990;14317 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02245 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-208079) 67108864, degreeTerms% "02245 1;02247 \
    -1;05824 -1;08892 -1;06769 -1;09350 -1;08806 -1;12105 -1;09300 -1;12226 -1;12748 -1;13621 -1;1\
    3006 -1;13824 -1;13601 -1;14041 -1;13804 -1;14317 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02247 P003.0966;05824 P003.1006;06769 P003.0971;08806 P003.0985;09300 R003.1014;08892 P003.099\
    2;09350 P003.0973;12105 P003.0986;12226 R003.1013;12748 P003.1003;13006 P003.0979;13601 P003.0\
    989;13804 P003.0980;13621 P003.0994;13824 P003.0981;14041 P003.0990;14317 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02245 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-686743) 67108864, degreeTerms% "02245 1;02246 \
    -1;08647 -1;10015 -1;12437 -1;12741 -1;09951 -1;11051 -1;12715 -1;13447 -1;12748 -1;13621 -1;1\
    3006 -1;13824 -1;13601 -1;14041 -1;13804 -1;14317 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02246 P003.0966;08647 P003.0997;12437 P003.0975;09951 P003.0987;12715 P003.0976;10015 P003.099\
    3;12741 P003.1002;11051 P003.0988;13447 P003.0978;12748 P003.1003;13006 P003.0979;13601 P003.0\
    989;13804 P003.0980;13621 P003.0994;13824 P003.0981;14041 P003.0990;14317 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01660 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-903889) 67108864, degreeTerms% "01660 1;01674 \
    -1;04200 -1;05813 -1;04438 -1;06996 -1;05799 -1;08525 -1;06968 -1;09470 -1;07386 -1;10207 -1;0\
    8042 -1;10920 -1;10179 -1;11470 -1;10892 -1;11752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01674 P002.0776;04200 P002.0782;04438 R003.1004;05799 P002.0784;06968 P002.0785;05813 P002.078\
    6;06996 R003.1005;08525 P002.0788;09470 P002.0789;07386 P002.0790;08042 P002.0791;10179 P002.0\
    792;10892 P002.0793;10207 P002.0794;10920 P002.0795;11470 P002.0796;11752 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01660 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (307021) 67108864, degreeTerms% "01660 1;01662 -\
    1;05407 -1;05813 -1;06638 -1;06996 -1;08442 -1;08525 -1;09320 -1;09470 -1;10012 -1;10207 -1;10\
    687 -1;10920 -1;11245 -1;11470 -1;11597 -1;11752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01662 P002.0776;05407 P002.0816;05813 P002.0786;06638 P002.0800;06996 R003.1005;08442 P002.080\
    8;08525 P002.0788;09320 P002.0801;09470 P002.0789;10012 P002.0812;10207 P002.0794;10687 P002.0\
    804;10920 P002.0795;11245 P002.0810;11470 P002.0796;11597 P002.0805;11752 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01660 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (234689) 33554432, degreeTerms% "01660 1;01669 -\
    1;04275 -1;04438 -1;06638 -1;06996 -1;06587 -1;06968 -1;09320 -1;09470 -1;07679 -1;08042 -1;10\
    687 -1;10920 -1;10657 -1;10892 -1;11597 -1;11752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01669 P002.0776;04275 P002.0818;04438 R003.1004;06587 P002.0799;06968 P002.0785;06638 P002.080\
    0;06996 R003.1005;09320 P002.0801;09470 P002.0789;07679 P002.0819;08042 P002.0791;10657 P002.0\
    803;10892 P002.0793;10687 P002.0804;10920 P002.0795;11597 P002.0805;11752 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01660 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-615353) 67108864, degreeTerms% "01660 1;01665 \
    -1;05370 -1;05799 -1;08442 -1;08525 -1;06587 -1;06968 -1;09320 -1;09470 -1;09982 -1;10179 -1;1\
    1245 -1;11470 -1;10657 -1;10892 -1;11597 -1;11752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01665 P002.0776;05370 P002.0807;05799 P002.0784;06587 P002.0799;06968 P002.0785;08442 P002.080\
    8;08525 P002.0788;09320 P002.0801;09470 P002.0789;09982 P002.0809;10179 P002.0792;10657 P002.0\
    803;10892 P002.0793;11245 P002.0810;11470 P002.0796;11597 P002.0805;11752 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05648
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05664


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01660 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-497619) 67108864, degreeTerms% "01660 1;01661 -\
    1;07190 -1;07386 -1;10012 -1;10207 -1;07679 -1;08042 -1;10687 -1;10920 -1;09982 -1;10179 -1;11\
    245 -1;11470 -1;10657 -1;10892 -1;11597 -1;11752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01661 P002.0776;07190 P002.0811;07386 P002.0790;07679 P002.0819;08042 P002.0791;09982 P002.080\
    9;10179 P002.0792;10657 P002.0803;10892 P002.0793;10012 P002.0812;10207 P002.0794;10687 P002.0\
    804;10920 P002.0795;11245 P002.0810;11470 P002.0796;11597 P002.0805;11752 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05402 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-65219) 8388608, degreeTerms% "05402 1;0540\
    8 -1;16332 -1;17013 -1;17107 -1;18611 -1;18197 -1;18918 -1;22024 -1;22652 -1;18337 -1;2231\
    6 -1;19255 -1;22878 -1;25725 -1;25957 -1;26279 -1;26982 -1;24209 -1;24266 -1;24850 -1;2649\
    5 -1;26596 -1;26717 -1;28255 -1;29002 -1;27607 -1;28430 -1;27931 -1;29080 -1;29202 -1;2934\
    6 -1;29490 -1;29659 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05408 R002.0936;16332 R002.0937;17013 R002.0938;17107 R002.0939;18611 R002.0940;18197 R002.094\
    1;18918 R002.0942;22024 R002.0943;22652 R002.0944;18337 R002.0945;22316 R002.0946;19255 R002.0\
    947;22878 R002.0948;25725 R002.0949;25957 R002.0950;26279 R002.0951;26982 R002.0952;24209 R002\
    .0953;24266 R002.0954;24850 R002.0955;26495 R002.0956;26596 R002.0957;26717 R002.0958;28255 R0\
    02.0959;29002 R003.0960;27607 R003.0961;28430 R003.0962;27931 R003.0963;29080 R003.0964;29202 \
    R003.0965;29346 R003.0966;29490 R003.0967;29659 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05402 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-366299) 33554432, degreeTerms% "05402 1;05407 -\
    1;16465 -1;17013 -1;18429 -1;18611 -1;18509 -1;18918 -1;22574 -1;22652 -1;22138 -1;22316 -1;22\
    799 -1;22878 -1;25919 -1;25957 -1;26904 -1;26982 -1;22270 -1;24266 -1;25835 -1;26495 -1;26158 \
    -1;26717 -1;28956 -1;29002 -1;28364 -1;28430 -1;29037 -1;29080 -1;29268 -1;29346 -1;29568 -1;2\
    9659 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05407 R002.0936;16465 R003.0969;17013 R002.0938;18429 R003.1002;18611 R002.0940;18509 R003.097\
    1;18918 R002.0942;22574 R003.1003;22652 R002.0944;22138 R003.0973;22316 R002.0946;22799 R003.0\
    974;22878 R002.0948;25919 R003.0975;25957 R002.0950;26904 R003.0976;26982 R002.0952;22270 R003\
    .0977;24266 R002.0954;25835 R003.0978;26495 R002.0956;26158 R003.0979;26717 R002.0958;28956 R0\
    03.0980;29002 R003.0960;28364 R003.0981;28430 R003.0962;29037 R003.0982;29080 R003.0964;29268 \
    R003.0983;29346 R003.0966;29568 R003.0984;29659 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05402 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (4055) 524288, degreeTerms% "05402 1;05406 -1;168\
    87 -1;17107 -1;18429 -1;18611 -1;21897 -1;22024 -1;22574 -1;22652 -1;19092 -1;19255 -1;22799 -\
    1;22878 -1;26213 -1;26279 -1;26904 -1;26982 -1;24668 -1;24850 -1;25835 -1;26495 -1;28189 -1;28\
    255 -1;28956 -1;29002 -1;27865 -1;27931 -1;29037 -1;29080 -1;29412 -1;29490 -1;29568 -1;29659 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05406 R002.0936;16887 R003.1010;17107 R002.0939;18429 R003.1002;18611 R002.0940;21897 R003.098\
    6;22024 R002.0943;22574 R003.1003;22652 R002.0944;19092 R003.0987;19255 R002.0947;22799 R003.0\
    974;22878 R002.0948;26213 R003.0988;26279 R002.0951;26904 R003.0976;26982 R002.0952;24668 R003\
    .1011;24850 R002.0955;25835 R003.0978;26495 R002.0956;28189 R003.0990;28255 R002.0959;28956 R0\
    03.0980;29002 R003.0960;27865 R003.0991;27931 R003.0963;29037 R003.0982;29080 R003.0964;29412 \
    R003.0992;29490 R003.0967;29568 R003.0984;29659 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05402 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-26837) 16777216, degreeTerms% "05402 1;0540\
    5 -1;17957 -1;18197 -1;18509 -1;18918 -1;21897 -1;22024 -1;22574 -1;22652 -1;25686 -1;2572\
    5 -1;25919 -1;25957 -1;26213 -1;26279 -1;26904 -1;26982 -1;26024 -1;26596 -1;26158 -1;2671\
    7 -1;28189 -1;28255 -1;28956 -1;29002 -1;29136 -1;29202 -1;29268 -1;29346 -1;29412 -1;2949\
    0 -1;29568 -1;29659 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05405 R002.0936;17957 R003.1008;18197 R002.0941;18509 R003.0971;18918 R002.0942;21897 R003.098\
    6;22024 R002.0943;22574 R003.1003;22652 R002.0944;25686 R003.1009;25725 R002.0949;25919 R003.0\
    975;25957 R002.0950;26213 R003.0988;26279 R002.0951;26904 R003.0976;26982 R002.0952;26024 R003\
    .0995;26596 R002.0957;26158 R003.0979;26717 R002.0958;28189 R003.0990;28255 R002.0959;28956 R0\
    03.0980;29002 R003.0960;29136 R003.0996;29202 R003.0965;29268 R003.0983;29346 R003.0966;29412 \
    R003.0992;29490 R003.0967;29568 R003.0984;29659 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05402 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (853773) 67108864, degreeTerms% "05402 1;0540\
    4 -1;18154 -1;18337 -1;22138 -1;22316 -1;19092 -1;19255 -1;22799 -1;22878 -1;25686 -1;2572\
    5 -1;25919 -1;25957 -1;26213 -1;26279 -1;26904 -1;26982 -1;27552 -1;27607 -1;28364 -1;2843\
    0 -1;27865 -1;27931 -1;29037 -1;29080 -1;29136 -1;29202 -1;29268 -1;29346 -1;29412 -1;2949\
    0 -1;29568 -1;29659 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05404 R002.0936;18154 R003.0997;18337 R002.0945;22138 R003.0973;22316 R002.0946;19092 R003.098\
    7;19255 R002.0947;22799 R003.0974;22878 R002.0948;25686 R003.1009;25725 R002.0949;25919 R003.0\
    975;25957 R002.0950;26213 R003.0988;26279 R002.0951;26904 R003.0976;26982 R002.0952;27552 R003\
    .0998;27607 R003.0961;28364 R003.0981;28430 R003.0962;27865 R003.0991;27931 R003.0963;29037 R0\
    03.0982;29080 R003.0964;29136 R003.0996;29202 R003.0965;29268 R003.0983;29346 R003.0966;29412 \
    R003.0992;29490 R003.0967;29568 R003.0984;29659 R003.0968"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05402 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-458075) 67108864, degreeTerms% "05402 1;05403 -\
    1;21857 -1;24209 -1;22270 -1;24266 -1;24668 -1;24850 -1;25835 -1;26495 -1;26024 -1;26596 -1;26\
    158 -1;26717 -1;28189 -1;28255 -1;28956 -1;29002 -1;27552 -1;27607 -1;28364 -1;28430 -1;27865 \
    -1;27931 -1;29037 -1;29080 -1;29136 -1;29202 -1;29268 -1;29346 -1;29412 -1;29490 -1;29568 -1;2\
    9659 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05403 R002.0936;21857 R003.0999;24209 R002.0953;22270 R003.0977;24266 R002.0954;24668 R003.101\
    1;24850 R002.0955;25835 R003.0978;26495 R002.0956;26024 R003.0995;26596 R002.0957;26158 R003.0\
    979;26717 R002.0958;28189 R003.0990;28255 R002.0959;28956 R003.0980;29002 R003.0960;27552 R003\
    .0998;27607 R003.0961;28364 R003.0981;28430 R003.0962;27865 R003.0991;27931 R003.0963;29037 R0\
    03.0982;29080 R003.0964;29136 R003.0996;29202 R003.0965;29268 R003.0983;29346 R003.0966;29412 \
    R003.0992;29490 R003.0967;29568 R003.0984;29659 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02516 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-5866697) 67108864, degreeTerms% "02516 1;02518 \
    -1;05415 -1;07569 -1;07600 -1;10313 -1;09512 -1;10357 -1;12752 -1;13525 -1;09540 -1;12801 -1;1\
    0404 -1;13572 -1;12749 -1;13521 -1;13620 -1;14636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02518 P003.1128;05415 P003.1145;09512 P003.1116;07569 P003.1131;10357 P003.1117;09540 P003.113\
    8;12749 P003.1118;12801 P003.1132;13521 P003.1119;07600 P003.1146;12752 P003.1124;10313 P003.1\
    135;13525 P003.1125;10404 P003.1140;13620 P003.1126;13572 P003.1136;14636 P003.1127"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02516 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1513527) 33554432, degreeTerms% "02516 1;02523 -\
    1;05469 -1;07569 -1;09604 -1;10313 -1;07566 -1;10357 -1;12797 -1;13525 -1;09603 -1;12801 -1;12\
    819 -1;13572 -1;10309 -1;13521 -1;13567 -1;14636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02523 P003.1128;05469 P003.1129;07566 P003.1113;09603 P003.1130;10309 P003.1115;07569 P003.113\
    1;10357 P003.1117;12801 P003.1132;13521 P003.1119;09604 P003.1133;12797 P003.1121;12819 P003.1\
    134;13567 P003.1123;10313 P003.1135;13525 P003.1125;13572 P003.1136;14636 P003.1127"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02516 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (5826033) 67108864, degreeTerms% "02516 1;02517 -\
    1;05483 -1;07600 -1;09604 -1;10313 -1;09536 -1;12752 -1;12797 -1;13525 -1;07625 -1;10404 -1;12\
    819 -1;13572 -1;10400 -1;13620 -1;13567 -1;14636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02517 P003.1128;05483 R003.1017;09536 P003.1120;09604 P003.1133;12797 P003.1121;07625 P003.113\
    9;10400 P003.1122;12819 P003.1134;13567 P003.1123;07600 P003.1146;12752 P003.1124;10313 P003.1\
    135;13525 P003.1125;10404 P003.1140;13620 P003.1126;13572 P003.1136;14636 P003.1127"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02516 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3942811) 33554432, degreeTerms% "02516 1;0\
    2525 -1;05412 -1;09512 -1;07566 -1;10357 -1;09536 -1;12752 -1;12797 -1;13525 -1;07596 -1;1\
    2749 -1;10309 -1;13521 -1;10400 -1;13620 -1;13567 -1;14636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02525 P003.1128;05412 P003.1112;07566 P003.1113;07596 P003.1114;10309 P003.1115;09512 P003.111\
    6;10357 P003.1117;12749 P003.1118;13521 P003.1119;09536 P003.1120;12797 P003.1121;10400 P003.1\
    122;13567 P003.1123;12752 P003.1124;13525 P003.1125;13620 P003.1126;14636 P003.1127"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02516 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3761) 8388608, degreeTerms% "02516 1;02520 -1;\
    05480 -1;09540 -1;09603 -1;12801 -1;07625 -1;10404 -1;12819 -1;13572 -1;07596 -1;12749 -1;1030\
    9 -1;13521 -1;10400 -1;13620 -1;13567 -1;14636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02520 P003.1128;05480 P003.1137;07596 P003.1114;09603 P003.1130;10309 P003.1115;09540 P003.113\
    8;12749 P003.1118;12801 P003.1132;13521 P003.1119;07625 P003.1139;10400 P003.1122;12819 P003.1\
    134;13567 P003.1123;10404 P003.1140;13620 P003.1126;13572 P003.1136;14636 P003.1127"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05409 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-278799) 8388608, degreeTerms% "05409 1;05415 -\
    1;16333 -1;17111 -1;17117 -1;18715 -1;18216 -1;19098 -1;22326 -1;22965 -1;18224 -1;22335 -1;19\
    115 -1;22974 -1;25668 -1;26171 -1;26180 -1;27021 -1;24549 -1;24895 -1;24910 -1;27309 -1;27519 \
    -1;27823 -1;28488 -1;29148 -1;27534 -1;28497 -1;27840 -1;29158 -1;29682 -1;29799 -1;29805 -1;2\
    9891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05415 P003.1112;16333 R003.1018;17111 R003.1019;17117 R003.1020;18715 R003.1021;18216 R003.102\
    2;19098 R003.1023;22326 R003.1024;22965 R003.1025;18224 R003.1026;22335 R003.1027;19115 R003.1\
    028;22974 R003.1029;25668 R003.1030;26171 R003.1031;26180 R003.1032;27021 R003.1033;24549 R003\
    .1034;24895 R003.1035;24910 R003.1036;27309 R003.1037;27519 R003.1038;27823 R003.1039;28488 R0\
    03.1040;29148 R003.1041;27534 R003.1042;28497 R003.1043;27840 R003.1044;29158 R003.1045;29682 \
    R003.1046;29799 R003.1047;29805 R003.1048;29891 R003.1049"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05409 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-958899) 67108864, degreeTerms% "05409 1;05\
    414 -1;16896 -1;17111 -1;18612 -1;18715 -1;18962 -1;19098 -1;22885 -1;22965 -1;22153 -1;22\
    335 -1;22892 -1;22974 -1;26061 -1;26171 -1;26983 -1;27021 -1;24856 -1;24895 -1;27290 -1;27\
    309 -1;27757 -1;27823 -1;29082 -1;29148 -1;28442 -1;28497 -1;29092 -1;29158 -1;29733 -1;29\
    799 -1;29845 -1;29891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05414 P003.1112;16896 R003.1050;17111 R003.1019;18612 R003.1051;18715 R003.1021;18962 R003.105\
    2;19098 R003.1023;22885 R003.1053;22965 R003.1025;22153 R003.1054;22335 R003.1027;22892 R003.1\
    055;22974 R003.1029;26061 R003.1056;26171 R003.1031;26983 R003.1057;27021 R003.1033;24856 R003\
    .1058;24895 R003.1035;27290 R003.1059;27309 R003.1037;27757 R003.1060;27823 R003.1039;29082 R0\
    03.1061;29148 R003.1041;28442 R003.1062;28497 R003.1043;29092 R003.1063;29158 R003.1045;29733 \
    R003.1064;29799 R003.1047;29845 R003.1065;29891 R003.1049"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05409 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1601975) 33554432, degreeTerms% "05409 1;0\
    5413 -1;16903 -1;17117 -1;18612 -1;18715 -1;22145 -1;22326 -1;22885 -1;22965 -1;18968 -1;1\
    9115 -1;22892 -1;22974 -1;26070 -1;26180 -1;26983 -1;27021 -1;24864 -1;24910 -1;27290 -1;2\
    7309 -1;28433 -1;28488 -1;29082 -1;29148 -1;27773 -1;27840 -1;29092 -1;29158 -1;29739 -1;2\
    9805 -1;29845 -1;29891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05413 P003.1112;16903 R003.1066;17117 R003.1020;18612 R003.1051;18715 R003.1021;22145 R003.106\
    7;22326 R003.1024;22885 R003.1053;22965 R003.1025;18968 R003.1068;19115 R003.1028;22892 R003.1\
    055;22974 R003.1029;26070 R003.1069;26180 R003.1032;26983 R003.1057;27021 R003.1033;24864 R003\
    .1070;24910 R003.1036;27290 R003.1059;27309 R003.1037;28433 R003.1071;28488 R003.1040;29082 R0\
    03.1061;29148 R003.1041;27773 R003.1072;27840 R003.1044;29092 R003.1063;29158 R003.1045;29739 \
    R003.1073;29805 R003.1048;29845 R003.1065;29891 R003.1049"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05409 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3578971) 67108864, degreeTerms% "05409 1;0\
    5412 -1;17975 -1;18216 -1;18962 -1;19098 -1;22145 -1;22326 -1;22885 -1;22965 -1;24627 -1;2\
    5668 -1;26061 -1;26171 -1;26070 -1;26180 -1;26983 -1;27021 -1;27444 -1;27519 -1;27757 -1;2\
    7823 -1;28433 -1;28488 -1;29082 -1;29148 -1;29660 -1;29682 -1;29733 -1;29799 -1;29739 -1;2\
    9805 -1;29845 -1;29891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05412 P003.1112;17975 R003.1074;18216 R003.1022;18962 R003.1052;19098 R003.1023;22145 R003.106\
    7;22326 R003.1024;22885 R003.1053;22965 R003.1025;24627 R003.1075;25668 R003.1030;26061 R003.1\
    056;26171 R003.1031;26070 R003.1069;26180 R003.1032;26983 R003.1057;27021 R003.1033;27444 R003\
    .1076;27519 R003.1038;27757 R003.1060;27823 R003.1039;28433 R003.1071;28488 R003.1040;29082 R0\
    03.1061;29148 R003.1041;29660 R003.1077;29682 R003.1046;29733 R003.1064;29799 R003.1047;29739 \
    R003.1073;29805 R003.1048;29845 R003.1065;29891 R003.1049"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05680


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05409 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5054535) 67108864, degreeTerms% "05409 1;05\
    411 -1;17979 -1;18224 -1;22153 -1;22335 -1;18968 -1;19115 -1;22892 -1;22974 -1;24627 -1;25\
    668 -1;26061 -1;26171 -1;26070 -1;26180 -1;26983 -1;27021 -1;27456 -1;27534 -1;28442 -1;28\
    497 -1;27773 -1;27840 -1;29092 -1;29158 -1;29660 -1;29682 -1;29733 -1;29799 -1;29739 -1;29\
    805 -1;29845 -1;29891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05411 P003.1112;17979 R003.1078;18224 R003.1026;22153 R003.1054;22335 R003.1027;18968 R003.106\
    8;19115 R003.1028;22892 R003.1055;22974 R003.1029;24627 R003.1075;25668 R003.1030;26061 R003.1\
    056;26171 R003.1031;26070 R003.1069;26180 R003.1032;26983 R003.1057;27021 R003.1033;27456 R003\
    .1079;27534 R003.1042;28442 R003.1062;28497 R003.1043;27773 R003.1072;27840 R003.1044;29092 R0\
    03.1063;29158 R003.1045;29660 R003.1077;29682 R003.1046;29733 R003.1064;29799 R003.1047;29739 \
    R003.1073;29805 R003.1048;29845 R003.1065;29891 R003.1049"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05409 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (537031) 33554432, degreeTerms% "05409 1;0541\
    0 -1;24467 -1;24549 -1;24856 -1;24895 -1;24864 -1;24910 -1;27290 -1;27309 -1;27444 -1;2751\
    9 -1;27757 -1;27823 -1;28433 -1;28488 -1;29082 -1;29148 -1;27456 -1;27534 -1;28442 -1;2849\
    7 -1;27773 -1;27840 -1;29092 -1;29158 -1;29660 -1;29682 -1;29733 -1;29799 -1;29739 -1;2980\
    5 -1;29845 -1;29891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05410 P003.1112;24467 R003.1080;24549 R003.1034;24856 R003.1058;24895 R003.1035;24864 R003.107\
    0;24910 R003.1036;27290 R003.1059;27309 R003.1037;27444 R003.1076;27519 R003.1038;27757 R003.1\
    060;27823 R003.1039;28433 R003.1071;28488 R003.1040;29082 R003.1061;29148 R003.1041;27456 R003\
    .1079;27534 R003.1042;28442 R003.1062;28497 R003.1043;27773 R003.1072;27840 R003.1044;29092 R0\
    03.1063;29158 R003.1045;29660 R003.1077;29682 R003.1046;29733 R003.1064;29799 R003.1047;29739 \
    R003.1073;29805 R003.1048;29845 R003.1065;29891 R003.1049"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02535 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3356743) 33554432, degreeTerms% "02535 1;02538 \
    -1;05420 -1;07576 -2;10318 -1;09519 -2;10371 -2;12765 -2;13532 -2;12783 -1;13561 -2;14642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02538 P003.1128;05420 P003.1112;07576 P003.1113;07576 P003.1114;10318 P003.1115;09519 P003.111\
    6;10371 P003.1117;12765 P003.1118;13532 P003.1119;09519 P003.1120;12765 P003.1121;10371 P003.1\
    122;13532 P003.1123;12783 P003.1124;13561 P003.1125;13561 P003.1141;14642 P003.1127"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02535 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (3718631) 67108864, degreeTerms% "02535 1;02537 -\
    1;05476 -1;07576 -1;09610 -1;10318 -1;07590 -1;10371 -1;12807 -2;13532 -2;09569 -1;12765 -1;10\
    349 -1;13561 -1;13574 -1;14642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02537 P003.1142;05476 P003.1129;07576 P003.1113;09610 P003.1130;10318 P003.1115;07590 P003.113\
    1;10371 P003.1117;12807 P003.1132;13532 P003.1119;09569 P003.1143;12765 P003.1121;12807 P003.1\
    144;13532 P003.1123;10349 P003.1135;13561 P003.1125;13574 P003.1136;14642 P003.1127"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02535 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (3718631) 67108864, degreeTerms% "02535 1;02537 -\
    1;05476 -1;07576 -1;09610 -1;10318 -1;09569 -1;12765 -1;12807 -2;13532 -2;07590 -1;10371 -1;10\
    349 -1;13561 -1;13574 -1;14642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02537 P003.1142;05476 P003.1129;07576 P003.1113;09610 P003.1130;10318 P003.1115;07590 P003.113\
    1;10371 P003.1117;12807 P003.1132;13532 P003.1119;09569 P003.1143;12765 P003.1121;12807 P003.1\
    144;13532 P003.1123;10349 P003.1135;13561 P003.1125;13574 P003.1136;14642 P003.1127"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02535 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1721859) 33554432, degreeTerms% "02535 1;02536 \
    -1;05445 -1;09519 -1;07590 -1;10371 -1;09569 -1;12765 -1;12807 -1;13532 -1;07609 -1;12783 -1;1\
    0349 -2;13561 -2;13574 -1;14642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02536 P003.1142;05445 P003.1145;09519 P003.1116;07590 P003.1131;10371 P003.1117;09569 P003.113\
    8;12765 P003.1118;12807 P003.1132;13532 P003.1119;07609 P003.1146;12783 P003.1124;10349 P003.1\
    135;13561 P003.1125;10349 P003.1147;13561 P003.1141;13574 P003.1136;14642 P003.1127"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02535 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1721859) 33554432, degreeTerms% "02535 1;02536 \
    -1;05445 -1;09519 -1;09569 -1;12765 -1;07590 -1;10371 -1;12807 -1;13532 -1;07609 -1;12783 -1;1\
    0349 -2;13561 -2;13574 -1;14642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02536 P003.1142;05445 P003.1145;09519 P003.1116;07590 P003.1131;10371 P003.1117;09569 P003.113\
    8;12765 P003.1118;12807 P003.1132;13532 P003.1119;07609 P003.1146;12783 P003.1124;10349 P003.1\
    135;13561 P003.1125;10349 P003.1147;13561 P003.1141;13574 P003.1136;14642 P003.1127"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05416 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2530395) 33554432, degreeTerms% "05416 1;05420 \
    -1;16334 -1;17112 -2;18716 -1;18217 -2;19100 -2;22328 -2;22966 -2;25669 -1;26172 -2;27022 -1;2\
    4550 -1;24897 -2;27310 -1;27521 -2;27825 -2;28489 -2;29149 -2;29683 -1;29800 -2;29892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05420 P003.1112;16334 R003.1018;17112 R003.1019;17112 R003.1020;18716 R003.1021;18217 R003.102\
    2;19100 R003.1023;22328 R003.1024;22966 R003.1025;18217 R003.1026;22328 R003.1027;19100 R003.1\
    028;22966 R003.1029;25669 R003.1030;26172 R003.1031;26172 R003.1032;27022 R003.1033;24550 R003\
    .1034;24897 R003.1035;24897 R003.1036;27310 R003.1037;27521 R003.1038;27825 R003.1039;28489 R0\
    03.1040;29149 R003.1041;27521 R003.1042;28489 R003.1043;27825 R003.1044;29149 R003.1045;29683 \
    R003.1046;29800 R003.1047;29800 R003.1048;29892 R003.1049"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05416 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2204827) 33554432, degreeTerms% "05416 1;05419 \
    -1;16897 -1;17112 -1;18613 -1;18716 -1;18963 -1;19100 -1;22886 -2;22966 -2;22146 -1;22328 -1;2\
    6062 -1;26172 -1;26984 -1;27022 -1;24858 -1;24897 -1;27291 -1;27310 -1;27759 -1;27825 -1;2908\
    3 -2;29149 -2;28434 -1;28489 -1;29734 -1;29800 -1;29846 -1;29892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05419 R003.1081;16897 R003.1050;17112 R003.1019;18613 R003.1051;18716 R003.1021;18963 R003.105\
    2;19100 R003.1023;22886 R003.1053;22966 R003.1025;22146 R003.1054;22328 R003.1027;22886 R003.1\
    055;22966 R003.1029;26062 R003.1056;26172 R003.1031;26984 R003.1057;27022 R003.1033;24858 R003\
    .1058;24897 R003.1035;27291 R003.1082;27310 R003.1037;27759 R003.1060;27825 R003.1039;29083 R0\
    03.1061;29149 R003.1041;28434 R003.1062;28489 R003.1043;29083 R003.1063;29149 R003.1045;29734 \
    R003.1064;29800 R003.1047;29846 R003.1065;29892 R003.1049"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05416 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2204827) 33554432, degreeTerms% "05416 1;05419 \
    -1;16897 -1;17112 -1;18613 -1;18716 -1;22146 -1;22328 -1;22886 -2;22966 -2;18963 -1;19100 -1;2\
    6062 -1;26172 -1;26984 -1;27022 -1;24858 -1;24897 -1;27291 -1;27310 -1;28434 -1;28489 -1;2908\
    3 -2;29149 -2;27759 -1;27825 -1;29734 -1;29800 -1;29846 -1;29892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05419 R003.1081;16897 R003.1050;17112 R003.1019;18613 R003.1051;18716 R003.1021;18963 R003.105\
    2;19100 R003.1023;22886 R003.1053;22966 R003.1025;22146 R003.1054;22328 R003.1027;22886 R003.1\
    055;22966 R003.1029;26062 R003.1056;26172 R003.1031;26984 R003.1057;27022 R003.1033;24858 R003\
    .1058;24897 R003.1035;27291 R003.1082;27310 R003.1037;27759 R003.1060;27825 R003.1039;29083 R0\
    03.1061;29149 R003.1041;28434 R003.1062;28489 R003.1043;29083 R003.1063;29149 R003.1045;29734 \
    R003.1064;29800 R003.1047;29846 R003.1065;29892 R003.1049"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05416 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-8947189) 67108864, degreeTerms% "05416 1;0\
    5418 -1;17976 -1;18217 -1;18963 -1;19100 -1;22146 -1;22328 -1;22886 -1;22966 -1;24630 -1;2\
    5669 -1;26062 -2;26172 -2;26984 -1;27022 -1;27446 -1;27521 -1;27759 -1;27825 -1;28434 -1;2\
    8489 -1;29083 -1;29149 -1;29661 -1;29683 -1;29734 -2;29800 -2;29846 -1;29892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05418 R003.1081;17976 R003.1074;18217 R003.1022;18963 R003.1052;19100 R003.1023;22146 R003.106\
    7;22328 R003.1024;22886 R003.1053;22966 R003.1025;24630 R003.1075;25669 R003.1030;26062 R003.1\
    056;26172 R003.1031;26062 R003.1069;26172 R003.1032;26984 R003.1057;27022 R003.1033;27446 R003\
    .1083;27521 R003.1038;27759 R003.1060;27825 R003.1039;28434 R003.1071;28489 R003.1040;29083 R0\
    03.1061;29149 R003.1041;29661 R003.1077;29683 R003.1046;29734 R003.1064;29800 R003.1047;29734 \
    R003.1073;29800 R003.1048;29846 R003.1065;29892 R003.1049"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05416 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-8947189) 67108864, degreeTerms% "05416 1;0\
    5418 -1;17976 -1;18217 -1;22146 -1;22328 -1;18963 -1;19100 -1;22886 -1;22966 -1;24630 -1;2\
    5669 -1;26062 -2;26172 -2;26984 -1;27022 -1;27446 -1;27521 -1;28434 -1;28489 -1;27759 -1;2\
    7825 -1;29083 -1;29149 -1;29661 -1;29683 -1;29734 -2;29800 -2;29846 -1;29892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05418 R003.1081;17976 R003.1074;18217 R003.1022;18963 R003.1052;19100 R003.1023;22146 R003.106\
    7;22328 R003.1024;22886 R003.1053;22966 R003.1025;24630 R003.1075;25669 R003.1030;26062 R003.1\
    056;26172 R003.1031;26062 R003.1069;26172 R003.1032;26984 R003.1057;27022 R003.1033;27446 R003\
    .1083;27521 R003.1038;27759 R003.1060;27825 R003.1039;28434 R003.1071;28489 R003.1040;29083 R0\
    03.1061;29149 R003.1041;29661 R003.1077;29683 R003.1046;29734 R003.1064;29800 R003.1047;29734 \
    R003.1073;29800 R003.1048;29846 R003.1065;29892 R003.1049"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05416 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (552801) 67108864, degreeTerms% "05416 1;05417 -\
    1;24468 -1;24550 -1;24858 -2;24897 -2;27291 -1;27310 -1;27446 -2;27521 -2;27759 -2;27825 -2;28\
    434 -2;28489 -2;29083 -2;29149 -2;29661 -1;29683 -1;29734 -2;29800 -2;29846 -1;29892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05417 P003.1112;24468 R003.1080;24550 R003.1034;24858 R003.1058;24897 R003.1035;24858 R003.108\
    4;24897 R003.1036;27291 R003.1082;27310 R003.1037;27446 R003.1083;27521 R003.1038;27759 R003.1\
    060;27825 R003.1039;28434 R003.1071;28489 R003.1040;29083 R003.1061;29149 R003.1041;27446 R003\
    .1079;27521 R003.1042;28434 R003.1062;28489 R003.1043;27759 R003.1072;27825 R003.1044;29083 R0\
    03.1063;29149 R003.1045;29661 R003.1077;29683 R003.1046;29734 R003.1064;29800 R003.1047;29734 \
    R003.1073;29800 R003.1048;29846 R003.1065;29892 R003.1049"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05421 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-7838123) 67108864, degreeTerms% "05421 1;0\
    5427 -1;16335 -1;17113 -1;17119 -1;18717 -1;18219 -1;19101 -1;22329 -1;22967 -1;18226 -1;2\
    2336 -1;19116 -1;22975 -1;25671 -1;26173 -1;26181 -1;27023 -1;24545 -1;24896 -1;24904 -1;2\
    7311 -1;27520 -1;27824 -1;28490 -1;29150 -1;27528 -1;28498 -1;27833 -1;29159 -1;29684 -1;2\
    9801 -1;29806 -1;29893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05427 P003.1112;16335 R003.1018;17113 R003.1019;17119 R003.1020;18717 R003.1021;18219 R003.102\
    2;19101 R003.1023;22329 R003.1024;22967 R003.1025;18226 R003.1026;22336 R003.1027;19116 R003.1\
    028;22975 R003.1029;25671 R003.1030;26173 R003.1031;26181 R003.1032;27023 R003.1033;24545 R003\
    .1034;24896 R003.1035;24904 R003.1036;27311 R003.1037;27520 R003.1038;27824 R003.1039;28490 R0\
    03.1040;29150 R003.1041;27528 R003.1042;28498 R003.1043;27833 R003.1044;29159 R003.1045;29684 \
    R003.1046;29801 R003.1047;29806 R003.1048;29893 R003.1049"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05421 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (858861) 16777216, degreeTerms% "05421 1;05426 -\
    1;16898 -1;17113 -1;18614 -1;18717 -1;18964 -1;19101 -1;22887 -1;22967 -1;22154 -1;22336 -1;22\
    893 -1;22975 -1;26063 -1;26173 -1;26985 -1;27023 -1;24857 -1;24896 -1;27291 -1;27311 -1;27758 \
    -1;27824 -1;29084 -1;29150 -1;28443 -1;28498 -1;29093 -1;29159 -1;29735 -1;29801 -1;29847 -1;2\
    9893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05426 P003.1112;16898 R003.1050;17113 R003.1019;18614 R003.1051;18717 R003.1021;18964 R003.105\
    2;19101 R003.1023;22887 R003.1053;22967 R003.1025;22154 R003.1054;22336 R003.1027;22893 R003.1\
    055;22975 R003.1029;26063 R003.1056;26173 R003.1031;26985 R003.1057;27023 R003.1033;24857 R003\
    .1085;24896 R003.1035;27291 R003.1086;27311 R003.1037;27758 R003.1060;27824 R003.1039;29084 R0\
    03.1061;29150 R003.1041;28443 R003.1062;28498 R003.1043;29093 R003.1063;29159 R003.1045;29735 \
    R003.1064;29801 R003.1047;29847 R003.1065;29893 R003.1049"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05421 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1102577) 33554432, degreeTerms% "05421 1;0\
    5425 -1;16904 -1;17119 -1;18614 -1;18717 -1;22147 -1;22329 -1;22887 -1;22967 -1;18969 -1;1\
    9116 -1;22893 -1;22975 -1;26071 -1;26181 -1;26985 -1;27023 -1;24858 -1;24904 -1;27291 -1;2\
    7311 -1;28435 -1;28490 -1;29084 -1;29150 -1;27767 -1;27833 -1;29093 -1;29159 -1;29740 -1;2\
    9806 -1;29847 -1;29893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05425 P003.1112;16904 R003.1066;17119 R003.1020;18614 R003.1051;18717 R003.1021;22147 R003.106\
    7;22329 R003.1024;22887 R003.1053;22967 R003.1025;18969 R003.1068;19116 R003.1028;22893 R003.1\
    055;22975 R003.1029;26071 R003.1069;26181 R003.1032;26985 R003.1057;27023 R003.1033;24858 R003\
    .1070;24904 R003.1036;27291 R003.1086;27311 R003.1037;28435 R003.1071;28490 R003.1040;29084 R0\
    03.1061;29150 R003.1041;27767 R003.1072;27833 R003.1044;29093 R003.1063;29159 R003.1045;29740 \
    R003.1073;29806 R003.1048;29847 R003.1065;29893 R003.1049"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05680
end
end

/- ENReplay.Batches.Degree.B0089 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows05696


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05421 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1184257) 16777216, degreeTerms% "05421 1;05\
    424 -1;17977 -1;18219 -1;18964 -1;19101 -1;22147 -1;22329 -1;22887 -1;22967 -1;24633 -1;25\
    671 -1;26063 -1;26173 -1;26071 -1;26181 -1;26985 -1;27023 -1;27445 -1;27520 -1;27758 -1;27\
    824 -1;28435 -1;28490 -1;29084 -1;29150 -1;29662 -1;29684 -1;29735 -1;29801 -1;29740 -1;29\
    806 -1;29847 -1;29893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05424 P003.1112;17977 R003.1074;18219 R003.1022;18964 R003.1052;19101 R003.1023;22147 R003.106\
    7;22329 R003.1024;22887 R003.1053;22967 R003.1025;24633 R003.1075;25671 R003.1030;26063 R003.1\
    056;26173 R003.1031;26071 R003.1069;26181 R003.1032;26985 R003.1057;27023 R003.1033;27445 R003\
    .1083;27520 R003.1038;27758 R003.1060;27824 R003.1039;28435 R003.1071;28490 R003.1040;29084 R0\
    03.1061;29150 R003.1041;29662 R003.1077;29684 R003.1046;29735 R003.1064;29801 R003.1047;29740 \
    R003.1073;29806 R003.1048;29847 R003.1065;29893 R003.1049"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05421 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-331059) 2097152, degreeTerms% "05421 1;0542\
    3 -1;17980 -1;18226 -1;22154 -1;22336 -1;18969 -1;19116 -1;22893 -1;22975 -1;24633 -1;2567\
    1 -1;26063 -1;26173 -1;26071 -1;26181 -1;26985 -1;27023 -1;27450 -1;27528 -1;28443 -1;2849\
    8 -1;27767 -1;27833 -1;29093 -1;29159 -1;29662 -1;29684 -1;29735 -1;29801 -1;29740 -1;2980\
    6 -1;29847 -1;29893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05423 P003.1112;17980 R003.1078;18226 R003.1026;22154 R003.1054;22336 R003.1027;18969 R003.106\
    8;19116 R003.1028;22893 R003.1055;22975 R003.1029;24633 R003.1075;25671 R003.1030;26063 R003.1\
    056;26173 R003.1031;26071 R003.1069;26181 R003.1032;26985 R003.1057;27023 R003.1033;27450 R003\
    .1079;27528 R003.1042;28443 R003.1062;28498 R003.1043;27767 R003.1072;27833 R003.1044;29093 R0\
    03.1063;29159 R003.1045;29662 R003.1077;29684 R003.1046;29735 R003.1064;29801 R003.1047;29740 \
    R003.1073;29806 R003.1048;29847 R003.1065;29893 R003.1049"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05421 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (428111) 33554432, degreeTerms% "05421 1;0542\
    2 -1;24463 -1;24545 -1;24857 -1;24896 -1;24858 -1;24904 -1;27291 -1;27311 -1;27445 -1;2752\
    0 -1;27758 -1;27824 -1;28435 -1;28490 -1;29084 -1;29150 -1;27450 -1;27528 -1;28443 -1;2849\
    8 -1;27767 -1;27833 -1;29093 -1;29159 -1;29662 -1;29684 -1;29735 -1;29801 -1;29740 -1;2980\
    6 -1;29847 -1;29893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05422 P003.1112;24463 R003.1080;24545 R003.1034;24857 R003.1085;24896 R003.1035;24858 R003.107\
    0;24904 R003.1036;27291 R003.1086;27311 R003.1037;27445 R003.1083;27520 R003.1038;27758 R003.1\
    060;27824 R003.1039;28435 R003.1071;28490 R003.1040;29084 R003.1061;29150 R003.1041;27450 R003\
    .1079;27528 R003.1042;28443 R003.1062;28498 R003.1043;27767 R003.1072;27833 R003.1044;29093 R0\
    03.1063;29159 R003.1045;29662 R003.1077;29684 R003.1046;29735 R003.1064;29801 R003.1047;29740 \
    R003.1073;29806 R003.1048;29847 R003.1065;29893 R003.1049"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02546 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1067345) 8388608, degreeTerms% "02546 1;02550 -\
    1;05434 -1;07580 -1;07586 -1;10325 -1;09533 -1;10324 -1;12772 -1;13537 -1;09566 -1;12805 -1;10\
    338 -1;13543 -1;12776 -1;13540 -1;13595 -1;14647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02550 P003.1128;05434 P003.1129;07580 P003.1113;09533 P003.1130;10324 P003.1115;07586 P003.113\
    1;10325 P003.1117;12772 P003.1152;13537 P003.1119;09566 P003.1133;12805 P003.1121;12776 P003.1\
    134;13540 P003.1150;10338 P003.1135;13543 P003.1125;13595 P003.1136;14647 P003.1127"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02546 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-510021) 67108864, degreeTerms% "02546 1;02551 -\
    1;05433 -1;07580 -1;09531 -1;10325 -1;07584 -1;10324 -1;12771 -1;13537 -1;09563 -1;12805 -1;12\
    778 -1;13543 -1;10335 -1;13540 -1;13593 -1;14647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02551 P003.1128;05433 P003.1112;07580 P003.1113;07584 P003.1149;10324 P003.1115;09531 P003.111\
    6;10325 P003.1117;12771 P003.1118;13537 P003.1119;09563 P003.1120;12805 P003.1121;10335 P003.1\
    122;13540 P003.1150;12778 P003.1124;13543 P003.1125;13593 P003.1126;14647 P003.1127"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02546 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (324511) 8388608, degreeTerms% "02546 1;02548 -1;\
    05440 -1;07586 -1;09531 -1;10325 -1;09550 -1;12772 -1;12771 -1;13537 -1;07620 -1;10338 -1;1277\
    8 -1;13543 -1;10407 -1;13595 -1;13593 -1;14647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02548 P003.1128;05440 P003.1145;09531 P003.1116;07586 P003.1131;10325 P003.1117;09550 P003.115\
    1;12771 P003.1118;12772 P003.1152;13537 P003.1119;07620 P003.1146;12778 P003.1124;10338 P003.1\
    135;13543 P003.1125;10407 P003.1147;13593 P003.1126;13595 P003.1136;14647 P003.1127"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02546 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2273945) 33554432, degreeTerms% "02546 1;02549 \
    -1;05438 -1;09533 -1;07584 -1;10324 -1;09550 -1;12772 -1;12771 -1;13537 -1;07618 -1;12776 -1;1\
    0335 -1;13540 -1;10407 -1;13595 -1;13593 -1;14647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02549 P003.1128;05438 P003.1137;07584 P003.1149;09533 P003.1130;10324 P003.1115;09550 P003.115\
    1;12771 P003.1118;12772 P003.1152;13537 P003.1119;07618 P003.1139;10335 P003.1122;12776 P003.1\
    134;13540 P003.1150;10407 P003.1147;13593 P003.1126;13595 P003.1136;14647 P003.1127"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02546 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (3803257) 33554432, degreeTerms% "02546 1;02547 -\
    1;05487 -1;09566 -1;09563 -1;12805 -1;07620 -1;10338 -1;12778 -1;13543 -1;07618 -1;12776 -1;10\
    335 -1;13540 -1;10407 -1;13595 -1;13593 -1;14647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02547 P003.1128;05487 P003.1153;09563 P003.1120;09566 P003.1133;12805 P003.1121;07618 P003.113\
    9;10335 P003.1122;12776 P003.1134;13540 P003.1150;07620 P003.1146;12778 P003.1124;10338 P003.1\
    135;13543 P003.1125;10407 P003.1147;13593 P003.1126;13595 P003.1136;14647 P003.1127"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05428 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (785499) 33554432, degreeTerms% "05428 1;0543\
    4 -1;16336 -1;17114 -1;17120 -1;18718 -1;18222 -1;19103 -1;22330 -1;22969 -1;18229 -1;2233\
    7 -1;19118 -1;22977 -1;25675 -1;26175 -1;26183 -1;27028 -1;24551 -1;24899 -1;24912 -1;2731\
    5 -1;27522 -1;27827 -1;28494 -1;29155 -1;27535 -1;28502 -1;27842 -1;29164 -1;29688 -1;2980\
    2 -1;29807 -1;29894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05434 P003.1112;16336 R003.1018;17114 R003.1019;17120 R003.1020;18718 R003.1021;18222 R003.102\
    2;19103 R003.1023;22330 R003.1024;22969 R003.1025;18229 R003.1026;22337 R003.1027;19118 R003.1\
    028;22977 R003.1029;25675 R003.1030;26175 R003.1031;26183 R003.1032;27028 R003.1033;24551 R003\
    .1034;24899 R003.1035;24912 R003.1036;27315 R003.1037;27522 R003.1038;27827 R003.1039;28494 R0\
    03.1040;29155 R003.1041;27535 R003.1042;28502 R003.1043;27842 R003.1044;29164 R003.1045;29688 \
    R003.1046;29802 R003.1047;29807 R003.1048;29894 R003.1049"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05428 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1272795) 16777216, degreeTerms% "05428 1;05433 -\
    1;16899 -1;17114 -1;18615 -1;18718 -1;18965 -1;19103 -1;22888 -1;22969 -1;22155 -1;22337 -1;22\
    894 -1;22977 -1;26065 -1;26175 -1;26990 -1;27028 -1;24860 -1;24899 -1;27293 -1;27315 -1;27761 \
    -1;27827 -1;29089 -1;29155 -1;28447 -1;28502 -1;29098 -1;29164 -1;29736 -1;29802 -1;29848 -1;2\
    9894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05433 P003.1112;16899 R003.1050;17114 R003.1019;18615 R003.1051;18718 R003.1021;18965 R003.105\
    2;19103 R003.1023;22888 R003.1053;22969 R003.1025;22155 R003.1054;22337 R003.1027;22894 R003.1\
    055;22977 R003.1029;26065 R003.1056;26175 R003.1031;26990 R003.1057;27028 R003.1033;24860 R003\
    .1058;24899 R003.1035;27293 R003.1059;27315 R003.1037;27761 R003.1060;27827 R003.1039;29089 R0\
    03.1061;29155 R003.1041;28447 R003.1062;28502 R003.1043;29098 R003.1063;29164 R003.1045;29736 \
    R003.1064;29802 R003.1047;29848 R003.1065;29894 R003.1049"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05428 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1088681) 33554432, degreeTerms% "05428 1;0\
    5432 -1;16900 -1;17120 -1;18615 -1;18718 -1;22148 -1;22330 -1;22888 -1;22969 -1;18970 -1;1\
    9118 -1;22894 -1;22977 -1;26073 -1;26183 -1;26990 -1;27028 -1;24861 -1;24912 -1;27293 -1;2\
    7315 -1;28439 -1;28494 -1;29089 -1;29155 -1;27769 -1;27842 -1;29098 -1;29164 -1;29741 -1;2\
    9807 -1;29848 -1;29894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05432 P003.1112;16900 R003.1087;17120 R003.1020;18615 R003.1051;18718 R003.1021;22148 R003.106\
    7;22330 R003.1024;22888 R003.1053;22969 R003.1025;18970 R003.1068;19118 R003.1028;22894 R003.1\
    055;22977 R003.1029;26073 R003.1069;26183 R003.1032;26990 R003.1057;27028 R003.1033;24861 R003\
    .1088;24912 R003.1036;27293 R003.1059;27315 R003.1037;28439 R003.1071;28494 R003.1040;29089 R0\
    03.1061;29155 R003.1041;27769 R003.1089;27842 R003.1044;29098 R003.1063;29164 R003.1045;29741 \
    R003.1073;29807 R003.1048;29848 R003.1065;29894 R003.1049"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05428 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1787225) 8388608, degreeTerms% "05428 1;05\
    431 -1;17978 -1;18222 -1;18965 -1;19103 -1;22148 -1;22330 -1;22888 -1;22969 -1;24634 -1;25\
    675 -1;26065 -1;26175 -1;26073 -1;26183 -1;26990 -1;27028 -1;27447 -1;27522 -1;27761 -1;27\
    827 -1;28439 -1;28494 -1;29089 -1;29155 -1;29666 -1;29688 -1;29736 -1;29802 -1;29741 -1;29\
    807 -1;29848 -1;29894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05431 P003.1112;17978 R003.1074;18222 R003.1022;18965 R003.1052;19103 R003.1023;22148 R003.106\
    7;22330 R003.1024;22888 R003.1053;22969 R003.1025;24634 R003.1075;25675 R003.1030;26065 R003.1\
    056;26175 R003.1031;26073 R003.1069;26183 R003.1032;26990 R003.1057;27028 R003.1033;27447 R003\
    .1083;27522 R003.1038;27761 R003.1060;27827 R003.1039;28439 R003.1071;28494 R003.1040;29089 R0\
    03.1061;29155 R003.1041;29666 R003.1077;29688 R003.1046;29736 R003.1064;29802 R003.1047;29741 \
    R003.1073;29807 R003.1048;29848 R003.1065;29894 R003.1049"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05428 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-5352999) 33554432, degreeTerms% "05428 1;0\
    5430 -1;17983 -1;18229 -1;22155 -1;22337 -1;18970 -1;19118 -1;22894 -1;22977 -1;24634 -1;2\
    5675 -1;26065 -1;26175 -1;26073 -1;26183 -1;26990 -1;27028 -1;27457 -1;27535 -1;28447 -1;2\
    8502 -1;27769 -1;27842 -1;29098 -1;29164 -1;29666 -1;29688 -1;29736 -1;29802 -1;29741 -1;2\
    9807 -1;29848 -1;29894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05430 P003.1112;17983 R003.1078;18229 R003.1026;22155 R003.1054;22337 R003.1027;18970 R003.106\
    8;19118 R003.1028;22894 R003.1055;22977 R003.1029;24634 R003.1075;25675 R003.1030;26065 R003.1\
    056;26175 R003.1031;26073 R003.1069;26183 R003.1032;26990 R003.1057;27028 R003.1033;27457 R003\
    .1079;27535 R003.1042;28447 R003.1062;28502 R003.1043;27769 R003.1089;27842 R003.1044;29098 R0\
    03.1063;29164 R003.1045;29666 R003.1077;29688 R003.1046;29736 R003.1064;29802 R003.1047;29741 \
    R003.1073;29807 R003.1048;29848 R003.1065;29894 R003.1049"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05428 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (4311773) 67108864, degreeTerms% "05428 1;05\
    429 -1;24469 -1;24551 -1;24860 -1;24899 -1;24861 -1;24912 -1;27293 -1;27315 -1;27447 -1;27\
    522 -1;27761 -1;27827 -1;28439 -1;28494 -1;29089 -1;29155 -1;27457 -1;27535 -1;28447 -1;28\
    502 -1;27769 -1;27842 -1;29098 -1;29164 -1;29666 -1;29688 -1;29736 -1;29802 -1;29741 -1;29\
    807 -1;29848 -1;29894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05429 P003.1112;24469 R003.1080;24551 R003.1034;24860 R003.1058;24899 R003.1035;24861 R003.108\
    8;24912 R003.1036;27293 R003.1059;27315 R003.1037;27447 R003.1083;27522 R003.1038;27761 R003.1\
    060;27827 R003.1039;28439 R003.1071;28494 R003.1040;29089 R003.1061;29155 R003.1041;27457 R003\
    .1079;27535 R003.1042;28447 R003.1062;28502 R003.1043;27769 R003.1089;27842 R003.1044;29098 R0\
    03.1063;29164 R003.1045;29666 R003.1077;29688 R003.1046;29736 R003.1064;29802 R003.1047;29741 \
    R003.1073;29807 R003.1048;29848 R003.1065;29894 R003.1049"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02542 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3568957) 67108864, degreeTerms% "02542 1;0\
    2544 -1;05441 -1;07587 -1;07622 -1;10339 -1;09532 -1;10323 -1;12779 -1;13544 -1;09552 -1;1\
    2770 -1;10409 -1;13598 -1;12769 -1;13535 -1;13594 -1;14646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02544 P003.1128;05441 P003.1145;09532 P003.1116;07587 P003.1131;10323 P003.1117;09552 P003.115\
    1;12769 P003.1118;12770 P003.1152;13535 P003.1119;07622 P003.1146;12779 P003.1124;10339 P003.1\
    135;13544 P003.1125;10409 P003.1147;13594 P003.1126;13598 P003.1136;14646 P003.1127"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02542 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (7059553) 67108864, degreeTerms% "02542 1;02548 \
    -1;05432 -1;07587 -1;09564 -1;10339 -1;07579 -1;10323 -1;12803 -1;13544 -1;09530 -1;12770 -1;1\
    2774 -1;13598 -1;10321 -1;13535 -1;13539 -1;14646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02548 P003.1128;05432 P003.1129;07579 P003.1113;09530 P003.1130;10321 P003.1115;07587 P003.113\
    1;10323 P003.1117;12770 P003.1152;13535 P003.1119;09564 P003.1133;12803 P003.1121;12774 P003.1\
    134;13539 P003.1150;10339 P003.1135;13544 P003.1125;13598 P003.1136;14646 P003.1127"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05712


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02542 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (2681275) 33554432, degreeTerms% "02542 1;02543 -\
    1;05488 -1;07622 -1;09564 -1;10339 -1;09562 -1;12779 -1;12803 -1;13544 -1;07619 -1;10409 -1;12\
    774 -1;13598 -1;10334 -1;13594 -1;13539 -1;14646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02543 P003.1128;05488 P003.1153;09562 P003.1120;09564 P003.1133;12803 P003.1121;07619 P003.113\
    9;10334 P003.1122;12774 P003.1134;13539 P003.1150;07622 P003.1146;12779 P003.1124;10339 P003.1\
    135;13544 P003.1125;10409 P003.1147;13594 P003.1126;13598 P003.1136;14646 P003.1127"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02542 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1413209) 8388608, degreeTerms% "02542 1;02549 -\
    1;05431 -1;09532 -1;07579 -1;10323 -1;09562 -1;12779 -1;12803 -1;13544 -1;07583 -1;12769 -1;10\
    321 -1;13535 -1;10334 -1;13594 -1;13539 -1;14646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02549 P003.1148;05431 P003.1112;07579 P003.1113;07583 P003.1149;10321 P003.1115;09532 P003.111\
    6;10323 P003.1117;12769 P003.1118;13535 P003.1119;09562 P003.1120;12803 P003.1121;10334 P003.1\
    122;13539 P003.1150;12779 P003.1124;13544 P003.1125;13594 P003.1126;14646 P003.1127"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02542 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1155719) 33554432, degreeTerms% "02542 1;02545 -\
    1;05437 -1;09552 -1;09530 -1;12770 -1;07619 -1;10409 -1;12774 -1;13598 -1;07583 -1;12769 -1;10\
    321 -1;13535 -1;10334 -1;13594 -1;13539 -1;14646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02545 P003.1128;05437 P003.1137;07583 P003.1149;09530 P003.1130;10321 P003.1115;09552 P003.115\
    1;12769 P003.1118;12770 P003.1152;13535 P003.1119;07619 P003.1139;10334 P003.1122;12774 P003.1\
    134;13539 P003.1150;10409 P003.1147;13594 P003.1126;13598 P003.1136;14646 P003.1127"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05435 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1194745) 67108864, degreeTerms% "05435 1;05\
    441 -1;16337 -1;17115 -1;17123 -1;18720 -1;18223 -1;19104 -1;22331 -1;22970 -1;18227 -1;22\
    339 -1;19121 -1;22981 -1;25674 -1;26176 -1;26187 -1;27029 -1;24552 -1;24900 -1;24915 -1;27\
    316 -1;27523 -1;27828 -1;28495 -1;29156 -1;27539 -1;28504 -1;27846 -1;29166 -1;29689 -1;29\
    803 -1;29809 -1;29895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05441 P003.1112;16337 R003.1018;17115 R003.1019;17123 R003.1020;18720 R003.1021;18223 R003.102\
    2;19104 R003.1023;22331 R003.1024;22970 R003.1025;18227 R003.1026;22339 R003.1027;19121 R003.1\
    028;22981 R003.1029;25674 R003.1030;26176 R003.1031;26187 R003.1032;27029 R003.1033;24552 R003\
    .1034;24900 R003.1035;24915 R003.1036;27316 R003.1037;27523 R003.1038;27828 R003.1039;28495 R0\
    03.1040;29156 R003.1041;27539 R003.1042;28504 R003.1043;27846 R003.1044;29166 R003.1045;29689 \
    R003.1046;29803 R003.1047;29809 R003.1048;29895 R003.1049"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05435 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-27929) 16777216, degreeTerms% "05435 1;0544\
    0 -1;16900 -1;17115 -1;18617 -1;18720 -1;18966 -1;19104 -1;22889 -1;22970 -1;22157 -1;2233\
    9 -1;22897 -1;22981 -1;26066 -1;26176 -1;26991 -1;27029 -1;24861 -1;24900 -1;27294 -1;2731\
    6 -1;27762 -1;27828 -1;29090 -1;29156 -1;28449 -1;28504 -1;29100 -1;29166 -1;29737 -1;2980\
    3 -1;29849 -1;29895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05440 P003.1112;16900 R003.1050;17115 R003.1019;18617 R003.1051;18720 R003.1021;18966 R003.105\
    2;19104 R003.1023;22889 R003.1053;22970 R003.1025;22157 R003.1054;22339 R003.1027;22897 R003.1\
    055;22981 R003.1029;26066 R003.1056;26176 R003.1031;26991 R003.1057;27029 R003.1033;24861 R003\
    .1058;24900 R003.1035;27294 R003.1059;27316 R003.1037;27762 R003.1060;27828 R003.1039;29090 R0\
    03.1061;29156 R003.1041;28449 R003.1062;28504 R003.1043;29100 R003.1063;29166 R003.1045;29737 \
    R003.1064;29803 R003.1047;29849 R003.1065;29895 R003.1049"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05435 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1441873) 33554432, degreeTerms% "05435 1;05\
    439 -1;16907 -1;17123 -1;18617 -1;18720 -1;22149 -1;22331 -1;22889 -1;22970 -1;18972 -1;19\
    121 -1;22897 -1;22981 -1;26077 -1;26187 -1;26991 -1;27029 -1;24866 -1;24915 -1;27294 -1;27\
    316 -1;28440 -1;28495 -1;29090 -1;29156 -1;27777 -1;27846 -1;29100 -1;29166 -1;29743 -1;29\
    809 -1;29849 -1;29895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05439 P003.1112;16907 R003.1066;17123 R003.1020;18617 R003.1051;18720 R003.1021;22149 R003.106\
    7;22331 R003.1024;22889 R003.1053;22970 R003.1025;18972 R003.1068;19121 R003.1028;22897 R003.1\
    055;22981 R003.1029;26077 R003.1069;26187 R003.1032;26991 R003.1057;27029 R003.1033;24866 R003\
    .1070;24915 R003.1036;27294 R003.1059;27316 R003.1037;28440 R003.1071;28495 R003.1040;29090 R0\
    03.1061;29156 R003.1041;27777 R003.1072;27846 R003.1044;29100 R003.1063;29166 R003.1045;29743 \
    R003.1073;29809 R003.1048;29849 R003.1065;29895 R003.1049"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05435 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-14838971) 67108864, degreeTerms% "05435 1;0\
    5438 -1;17978 -1;18223 -1;18966 -1;19104 -1;22149 -1;22331 -1;22889 -1;22970 -1;24631 -1;2\
    5674 -1;26066 -1;26176 -1;26077 -1;26187 -1;26991 -1;27029 -1;27447 -1;27523 -1;27762 -1;2\
    7828 -1;28440 -1;28495 -1;29090 -1;29156 -1;29667 -1;29689 -1;29737 -1;29803 -1;29743 -1;2\
    9809 -1;29849 -1;29895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05438 P003.1112;17978 R003.1090;18223 R003.1022;18966 R003.1052;19104 R003.1023;22149 R003.106\
    7;22331 R003.1024;22889 R003.1053;22970 R003.1025;24631 R003.1075;25674 R003.1030;26066 R003.1\
    056;26176 R003.1031;26077 R003.1069;26187 R003.1032;26991 R003.1057;27029 R003.1033;27447 R003\
    .1076;27523 R003.1038;27762 R003.1060;27828 R003.1039;28440 R003.1071;28495 R003.1040;29090 R0\
    03.1061;29156 R003.1041;29667 R003.1077;29689 R003.1046;29737 R003.1064;29803 R003.1047;29743 \
    R003.1073;29809 R003.1048;29849 R003.1065;29895 R003.1049"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05435 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-10432687) 67108864, degreeTerms% "05435 1;0\
    5437 -1;17981 -1;18227 -1;22157 -1;22339 -1;18972 -1;19121 -1;22897 -1;22981 -1;24631 -1;2\
    5674 -1;26066 -1;26176 -1;26077 -1;26187 -1;26991 -1;27029 -1;27460 -1;27539 -1;28449 -1;2\
    8504 -1;27777 -1;27846 -1;29100 -1;29166 -1;29667 -1;29689 -1;29737 -1;29803 -1;29743 -1;2\
    9809 -1;29849 -1;29895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05437 P003.1112;17981 R003.1078;18227 R003.1026;22157 R003.1054;22339 R003.1027;18972 R003.106\
    8;19121 R003.1028;22897 R003.1055;22981 R003.1029;24631 R003.1075;25674 R003.1030;26066 R003.1\
    056;26176 R003.1031;26077 R003.1069;26187 R003.1032;26991 R003.1057;27029 R003.1033;27460 R003\
    .1091;27539 R003.1042;28449 R003.1062;28504 R003.1043;27777 R003.1072;27846 R003.1044;29100 R0\
    03.1063;29166 R003.1045;29667 R003.1077;29689 R003.1046;29737 R003.1064;29803 R003.1047;29743 \
    R003.1073;29809 R003.1048;29849 R003.1065;29895 R003.1049"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05435 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3397097) 33554432, degreeTerms% "05435 1;05\
    436 -1;24470 -1;24552 -1;24861 -1;24900 -1;24866 -1;24915 -1;27294 -1;27316 -1;27447 -1;27\
    523 -1;27762 -1;27828 -1;28440 -1;28495 -1;29090 -1;29156 -1;27460 -1;27539 -1;28449 -1;28\
    504 -1;27777 -1;27846 -1;29100 -1;29166 -1;29667 -1;29689 -1;29737 -1;29803 -1;29743 -1;29\
    809 -1;29849 -1;29895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05436 P003.1112;24470 R003.1080;24552 R003.1034;24861 R003.1058;24900 R003.1035;24866 R003.107\
    0;24915 R003.1036;27294 R003.1059;27316 R003.1037;27447 R003.1076;27523 R003.1038;27762 R003.1\
    060;27828 R003.1039;28440 R003.1071;28495 R003.1040;29090 R003.1061;29156 R003.1041;27460 R003\
    .1091;27539 R003.1042;28449 R003.1062;28504 R003.1043;27777 R003.1072;27846 R003.1044;29100 R0\
    03.1063;29166 R003.1045;29667 R003.1077;29689 R003.1046;29737 R003.1064;29803 R003.1047;29743 \
    R003.1073;29809 R003.1048;29849 R003.1065;29895 R003.1049"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02527 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3660417) 33554432, degreeTerms% "02527 1;02528 \
    -1;05448 -1;07593 -1;07611 -1;10353 -1;09518 -1;10370 -1;12784 -1;13565 -1;09573 -1;12811 -1;1\
    0351 -1;13577 -1;12762 -1;13528 -1;13562 -1;14640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02528 P003.1128;05448 P003.1153;09518 P003.1120;09573 P003.1143;12762 P003.1121;07593 R003.109\
    2;10370 P003.1122;12811 P003.1144;13528 P003.1123;07611 P003.1146;12784 P003.1124;10351 P003.1\
    135;13562 P003.1125;10353 P003.1147;13565 P003.1141;13577 P003.1136;14640 P003.1127"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02527 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1053377) 33554432, degreeTerms% "02527 1;02531 \
    -1;05475 -1;07593 -1;09571 -1;10353 -1;07573 -1;10370 -1;12760 -1;13565 -1;09609 -1;12811 -1;1\
    2810 -1;13577 -1;10315 -1;13528 -1;13527 -1;14640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02531 P003.1128;05475 P003.1137;07573 P003.1114;09609 P003.1130;10315 P003.1115;09571 P003.113\
    8;12760 P003.1118;12810 P003.1132;13527 P003.1119;07593 R003.1092;10370 P003.1122;12811 P003.1\
    144;13528 P003.1123;10353 P003.1147;13565 P003.1141;13577 P003.1136;14640 P003.1127"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02527 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1240039) 67108864, degreeTerms% "02527 1;02529 \
    -1;05446 -1;07611 -1;09571 -1;10353 -1;09515 -1;12784 -1;12760 -1;13565 -1;07591 -1;10351 -1;1\
    2810 -1;13577 -1;10367 -1;13562 -1;13527 -1;14640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02529 P003.1128;05446 P003.1145;09515 P003.1116;07591 P003.1131;10367 P003.1117;09571 P003.113\
    8;12760 P003.1118;12810 P003.1132;13527 P003.1119;07611 P003.1146;12784 P003.1124;10351 P003.1\
    135;13562 P003.1125;10353 P003.1147;13565 P003.1141;13577 P003.1136;14640 P003.1127"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02527 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1379811) 16777216, degreeTerms% "02527 1;0\
    2536 -1;05418 -1;09518 -1;07573 -1;10370 -1;09515 -1;12784 -1;12760 -1;13565 -1;07572 -1;1\
    2762 -1;10315 -1;13528 -1;10367 -1;13562 -1;13527 -1;14640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02536 P003.1128;05418 P003.1112;07572 P003.1113;07573 P003.1114;10315 P003.1115;09515 P003.111\
    6;10367 P003.1117;12760 P003.1118;13527 P003.1119;09518 P003.1120;12762 P003.1121;10370 P003.1\
    122;13528 P003.1123;12784 P003.1124;13562 P003.1125;13565 P003.1141;14640 P003.1127"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02527 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-7997575) 67108864, degreeTerms% "02527 1;0\
    2532 -1;05473 -1;09573 -1;09609 -1;12811 -1;07591 -1;10351 -1;12810 -1;13577 -1;07572 -1;1\
    2762 -1;10315 -1;13528 -1;10367 -1;13562 -1;13527 -1;14640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02532 P003.1142;05473 P003.1129;07572 P003.1113;09609 P003.1130;10315 P003.1115;07591 P003.113\
    1;10367 P003.1117;12810 P003.1132;13527 P003.1119;09573 P003.1143;12762 P003.1121;12811 P003.1\
    144;13528 P003.1123;10351 P003.1135;13562 P003.1125;13577 P003.1136;14640 P003.1127"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05442 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (829999) 67108864, degreeTerms% "05442 1;05448 -\
    1;16338 -1;17116 -1;17121 -1;18722 -1;18220 -1;19106 -1;22332 -1;22973 -1;18230 -1;22338 -1;19\
    119 -1;22978 -1;25673 -1;26179 -1;26184 -1;27030 -1;24553 -1;24902 -1;24913 -1;27317 -1;27526 \
    -1;27831 -1;28496 -1;29157 -1;27536 -1;28503 -1;27843 -1;29165 -1;29690 -1;29804 -1;29808 -1;2\
    9896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05448 P003.1112;16338 R003.1018;17116 R003.1019;17121 R003.1020;18722 R003.1021;18220 R003.102\
    2;19106 R003.1023;22332 R003.1024;22973 R003.1025;18230 R003.1026;22338 R003.1027;19119 R003.1\
    028;22978 R003.1029;25673 R003.1030;26179 R003.1031;26184 R003.1032;27030 R003.1033;24553 R003\
    .1034;24902 R003.1035;24913 R003.1036;27317 R003.1037;27526 R003.1038;27831 R003.1039;28496 R0\
    03.1040;29157 R003.1041;27536 R003.1042;28503 R003.1043;27843 R003.1044;29165 R003.1045;29690 \
    R003.1046;29804 R003.1047;29808 R003.1048;29896 R003.1049"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05442 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1365331) 33554432, degreeTerms% "05442 1;0\
    5447 -1;16902 -1;17116 -1;18619 -1;18722 -1;18967 -1;19106 -1;22891 -1;22973 -1;22156 -1;2\
    2338 -1;22895 -1;22978 -1;26069 -1;26179 -1;26992 -1;27030 -1;24863 -1;24902 -1;27295 -1;2\
    7317 -1;27765 -1;27831 -1;29091 -1;29157 -1;28448 -1;28503 -1;29099 -1;29165 -1;29738 -1;2\
    9804 -1;29850 -1;29896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05447 P003.1112;16902 R003.1050;17116 R003.1019;18619 R003.1051;18722 R003.1021;18967 R003.105\
    2;19106 R003.1023;22891 R003.1053;22973 R003.1025;22156 R003.1054;22338 R003.1027;22895 R003.1\
    055;22978 R003.1029;26069 R003.1056;26179 R003.1031;26992 R003.1057;27030 R003.1033;24863 R003\
    .1058;24902 R003.1035;27295 R003.1059;27317 R003.1037;27765 R003.1060;27831 R003.1039;29091 R0\
    03.1061;29157 R003.1041;28448 R003.1062;28503 R003.1043;29099 R003.1063;29165 R003.1045;29738 \
    R003.1064;29804 R003.1047;29850 R003.1065;29896 R003.1049"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05728


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05442 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (585423) 67108864, degreeTerms% "05442 1;0544\
    6 -1;16905 -1;17121 -1;18619 -1;18722 -1;22150 -1;22332 -1;22891 -1;22973 -1;18971 -1;1911\
    9 -1;22895 -1;22978 -1;26074 -1;26184 -1;26992 -1;27030 -1;24865 -1;24913 -1;27295 -1;2731\
    7 -1;28441 -1;28496 -1;29091 -1;29157 -1;27774 -1;27843 -1;29099 -1;29165 -1;29742 -1;2980\
    8 -1;29850 -1;29896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05446 P003.1112;16905 R003.1066;17121 R003.1020;18619 R003.1051;18722 R003.1021;22150 R003.106\
    7;22332 R003.1024;22891 R003.1053;22973 R003.1025;18971 R003.1068;19119 R003.1028;22895 R003.1\
    055;22978 R003.1029;26074 R003.1069;26184 R003.1032;26992 R003.1057;27030 R003.1033;24865 R003\
    .1070;24913 R003.1036;27295 R003.1059;27317 R003.1037;28441 R003.1071;28496 R003.1040;29091 R0\
    03.1061;29157 R003.1041;27774 R003.1072;27843 R003.1044;29099 R003.1063;29165 R003.1045;29742 \
    R003.1073;29808 R003.1048;29850 R003.1065;29896 R003.1049"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05442 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-14216499) 67108864, degreeTerms% "05442 1;0\
    5445 -1;17976 -1;18220 -1;18967 -1;19106 -1;22150 -1;22332 -1;22891 -1;22973 -1;24628 -1;2\
    5673 -1;26069 -1;26179 -1;26074 -1;26184 -1;26992 -1;27030 -1;27446 -1;27526 -1;27765 -1;2\
    7831 -1;28441 -1;28496 -1;29091 -1;29157 -1;29668 -1;29690 -1;29738 -1;29804 -1;29742 -1;2\
    9808 -1;29850 -1;29896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05445 P003.1112;17976 R003.1090;18220 R003.1022;18967 R003.1052;19106 R003.1023;22150 R003.106\
    7;22332 R003.1024;22891 R003.1053;22973 R003.1025;24628 R003.1075;25673 R003.1030;26069 R003.1\
    056;26179 R003.1031;26074 R003.1069;26184 R003.1032;26992 R003.1057;27030 R003.1033;27446 R003\
    .1076;27526 R003.1038;27765 R003.1060;27831 R003.1039;28441 R003.1071;28496 R003.1040;29091 R0\
    03.1061;29157 R003.1041;29668 R003.1077;29690 R003.1046;29738 R003.1064;29804 R003.1047;29742 \
    R003.1073;29808 R003.1048;29850 R003.1065;29896 R003.1049"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05442 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2337619) 16777216, degreeTerms% "05442 1;05\
    444 -1;17984 -1;18230 -1;22156 -1;22338 -1;18971 -1;19119 -1;22895 -1;22978 -1;24628 -1;25\
    673 -1;26069 -1;26179 -1;26074 -1;26184 -1;26992 -1;27030 -1;27458 -1;27536 -1;28448 -1;28\
    503 -1;27774 -1;27843 -1;29099 -1;29165 -1;29668 -1;29690 -1;29738 -1;29804 -1;29742 -1;29\
    808 -1;29850 -1;29896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05444 P003.1112;17984 R003.1078;18230 R003.1026;22156 R003.1054;22338 R003.1027;18971 R003.106\
    8;19119 R003.1028;22895 R003.1055;22978 R003.1029;24628 R003.1075;25673 R003.1030;26069 R003.1\
    056;26179 R003.1031;26074 R003.1069;26184 R003.1032;26992 R003.1057;27030 R003.1033;27458 R003\
    .1079;27536 R003.1042;28448 R003.1062;28503 R003.1043;27774 R003.1072;27843 R003.1044;29099 R0\
    03.1063;29165 R003.1045;29668 R003.1077;29690 R003.1046;29738 R003.1064;29804 R003.1047;29742 \
    R003.1073;29808 R003.1048;29850 R003.1065;29896 R003.1049"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05442 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (2456691) 67108864, degreeTerms% "05442 1;05443 -\
    1;24471 -1;24553 -1;24863 -1;24902 -1;24865 -1;24913 -1;27295 -1;27317 -1;27446 -1;27526 -1;27\
    765 -1;27831 -1;28441 -1;28496 -1;29091 -1;29157 -1;27458 -1;27536 -1;28448 -1;28503 -1;27774 \
    -1;27843 -1;29099 -1;29165 -1;29668 -1;29690 -1;29738 -1;29804 -1;29742 -1;29808 -1;29850 -1;2\
    9896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05443 P003.1112;24471 R003.1080;24553 R003.1034;24863 R003.1058;24902 R003.1035;24865 R003.107\
    0;24913 R003.1036;27295 R003.1059;27317 R003.1037;27446 R003.1076;27526 R003.1038;27765 R003.1\
    060;27831 R003.1039;28441 R003.1071;28496 R003.1040;29091 R003.1061;29157 R003.1041;27458 R003\
    .1079;27536 R003.1042;28448 R003.1062;28503 R003.1043;27774 R003.1072;27843 R003.1044;29099 R0\
    03.1063;29165 R003.1045;29668 R003.1077;29690 R003.1046;29738 R003.1064;29804 R003.1047;29742 \
    R003.1073;29808 R003.1048;29850 R003.1065;29896 R003.1049"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05449 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4183227) 33554432, degreeTerms% "05449 1;05453 \
    -1;16339 -1;17124 -2;18723 -1;18237 -2;19122 -2;22341 -2;22982 -2;25682 -1;26188 -2;27031 -1;2\
    4543 -1;24903 -2;27318 -1;27527 -2;27832 -2;28505 -2;29167 -2;29691 -1;29810 -2;29897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05453 P003.1112;16339 R003.1018;17124 R003.1019;17124 R003.1020;18723 R003.1021;18237 R003.102\
    2;19122 R003.1023;22341 R003.1024;22982 R003.1025;18237 R003.1026;22341 R003.1027;19122 R003.1\
    028;22982 R003.1029;25682 R003.1030;26188 R003.1031;26188 R003.1032;27031 R003.1033;24543 R003\
    .1034;24903 R003.1035;24903 R003.1036;27318 R003.1037;27527 R003.1038;27832 R003.1039;28505 R0\
    03.1040;29167 R003.1041;27527 R003.1042;28505 R003.1043;27832 R003.1044;29167 R003.1045;29691 \
    R003.1046;29810 R003.1047;29810 R003.1048;29897 R003.1049"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05449 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (64163) 4194304, degreeTerms% "05449 1;05452 \
    -1;16908 -1;17124 -1;18620 -1;18723 -1;18973 -1;19122 -1;22898 -2;22982 -2;22160 -1;22341 \
    -1;26078 -1;26188 -1;26993 -1;27031 -1;24856 -1;24903 -1;27290 -1;27318 -1;27766 -1;27832 \
    -1;29101 -2;29167 -2;28450 -1;28505 -1;29744 -1;29810 -1;29851 -1;29897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05452 R003.1081;16908 R003.1050;17124 R003.1019;18620 R003.1051;18723 R003.1021;18973 R003.105\
    2;19122 R003.1023;22898 R003.1053;22982 R003.1025;22160 R003.1054;22341 R003.1027;22898 R003.1\
    055;22982 R003.1029;26078 R003.1056;26188 R003.1031;26993 R003.1057;27031 R003.1033;24856 R003\
    .1085;24903 R003.1035;27290 R003.1086;27318 R003.1037;27766 R003.1060;27832 R003.1039;29101 R0\
    03.1061;29167 R003.1041;28450 R003.1062;28505 R003.1043;29101 R003.1063;29167 R003.1045;29744 \
    R003.1064;29810 R003.1047;29851 R003.1065;29897 R003.1049"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05449 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (64163) 4194304, degreeTerms% "05449 1;05452 \
    -1;16908 -1;17124 -1;18620 -1;18723 -1;22160 -1;22341 -1;22898 -2;22982 -2;18973 -1;19122 \
    -1;26078 -1;26188 -1;26993 -1;27031 -1;24856 -1;24903 -1;27290 -1;27318 -1;28450 -1;28505 \
    -1;29101 -2;29167 -2;27766 -1;27832 -1;29744 -1;29810 -1;29851 -1;29897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05452 R003.1081;16908 R003.1050;17124 R003.1019;18620 R003.1051;18723 R003.1021;18973 R003.105\
    2;19122 R003.1023;22898 R003.1053;22982 R003.1025;22160 R003.1054;22341 R003.1027;22898 R003.1\
    055;22982 R003.1029;26078 R003.1056;26188 R003.1031;26993 R003.1057;27031 R003.1033;24856 R003\
    .1085;24903 R003.1035;27290 R003.1086;27318 R003.1037;27766 R003.1060;27832 R003.1039;29101 R0\
    03.1061;29167 R003.1041;28450 R003.1062;28505 R003.1043;29101 R003.1063;29167 R003.1045;29744 \
    R003.1064;29810 R003.1047;29851 R003.1065;29897 R003.1049"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05449 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-4978879) 67108864, degreeTerms% "05449 1;05451 \
    -1;17985 -1;18237 -1;18973 -1;19122 -1;22160 -1;22341 -1;22898 -1;22982 -1;24645 -1;25682 -1;2\
    6078 -2;26188 -2;26993 -1;27031 -1;27449 -1;27527 -1;27766 -1;27832 -1;28450 -1;28505 -1;2910\
    1 -1;29167 -1;29669 -1;29691 -1;29744 -2;29810 -2;29851 -1;29897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05451 R003.1081;17985 R003.1074;18237 R003.1022;18973 R003.1052;19122 R003.1023;22160 R003.106\
    7;22341 R003.1024;22898 R003.1053;22982 R003.1025;24645 R003.1075;25682 R003.1030;26078 R003.1\
    056;26188 R003.1031;26078 R003.1069;26188 R003.1032;26993 R003.1057;27031 R003.1033;27449 R003\
    .1083;27527 R003.1038;27766 R003.1060;27832 R003.1039;28450 R003.1071;28505 R003.1040;29101 R0\
    03.1061;29167 R003.1041;29669 R003.1077;29691 R003.1046;29744 R003.1064;29810 R003.1047;29744 \
    R003.1073;29810 R003.1048;29851 R003.1065;29897 R003.1049"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05449 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-4978879) 67108864, degreeTerms% "05449 1;05451 \
    -1;17985 -1;18237 -1;22160 -1;22341 -1;18973 -1;19122 -1;22898 -1;22982 -1;24645 -1;25682 -1;2\
    6078 -2;26188 -2;26993 -1;27031 -1;27449 -1;27527 -1;28450 -1;28505 -1;27766 -1;27832 -1;2910\
    1 -1;29167 -1;29669 -1;29691 -1;29744 -2;29810 -2;29851 -1;29897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05451 R003.1081;17985 R003.1074;18237 R003.1022;18973 R003.1052;19122 R003.1023;22160 R003.106\
    7;22341 R003.1024;22898 R003.1053;22982 R003.1025;24645 R003.1075;25682 R003.1030;26078 R003.1\
    056;26188 R003.1031;26078 R003.1069;26188 R003.1032;26993 R003.1057;27031 R003.1033;27449 R003\
    .1083;27527 R003.1038;27766 R003.1060;27832 R003.1039;28450 R003.1071;28505 R003.1040;29101 R0\
    03.1061;29167 R003.1041;29669 R003.1077;29691 R003.1046;29744 R003.1064;29810 R003.1047;29744 \
    R003.1073;29810 R003.1048;29851 R003.1065;29897 R003.1049"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05449 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2469135) 67108864, degreeTerms% "05449 1;05450 \
    -1;24462 -1;24543 -1;24856 -2;24903 -2;27290 -1;27318 -1;27449 -2;27527 -2;27766 -2;27832 -2;2\
    8450 -2;28505 -2;29101 -2;29167 -2;29669 -1;29691 -1;29744 -2;29810 -2;29851 -1;29897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05450 P003.1112;24462 R003.1080;24543 R003.1034;24856 R003.1085;24903 R003.1035;24856 R003.107\
    0;24903 R003.1036;27290 R003.1086;27318 R003.1037;27449 R003.1083;27527 R003.1038;27766 R003.1\
    060;27832 R003.1039;28450 R003.1071;28505 R003.1040;29101 R003.1061;29167 R003.1041;27449 R003\
    .1079;27527 R003.1042;28450 R003.1062;28505 R003.1043;27766 R003.1072;27832 R003.1044;29101 R0\
    03.1063;29167 R003.1045;29669 R003.1077;29691 R003.1046;29744 R003.1064;29810 R003.1047;29744 \
    R003.1073;29810 R003.1048;29851 R003.1065;29897 R003.1049"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05454 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-13025117) 67108864, degreeTerms% "05454 1;\
    05458 -1;16341 -1;17125 -2;18724 -1;18240 -2;19124 -2;22342 -2;22984 -2;25685 -1;26190 -2;\
    27034 -1;24546 -1;24906 -2;27321 -1;27529 -2;27835 -2;28509 -2;29172 -2;29693 -1;29811 -2;\
    29898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05458 P003.1112;16341 R003.1018;17125 R003.1019;17125 R003.1020;18724 R003.1021;18240 R003.102\
    2;19124 R003.1023;22342 R003.1024;22984 R003.1025;18240 R003.1026;22342 R003.1027;19124 R003.1\
    028;22984 R003.1029;25685 R003.1030;26190 R003.1031;26190 R003.1032;27034 R003.1033;24546 R003\
    .1034;24906 R003.1035;24906 R003.1036;27321 R003.1037;27529 R003.1038;27835 R003.1039;28509 R0\
    03.1040;29172 R003.1041;27529 R003.1042;28509 R003.1043;27835 R003.1044;29172 R003.1045;29693 \
    R003.1046;29811 R003.1047;29811 R003.1048;29898 R003.1049"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05454 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-654027) 16777216, degreeTerms% "05454 1;05457 \
    -1;16901 -1;17125 -1;18621 -1;18724 -1;18974 -1;19124 -1;22899 -2;22984 -2;22161 -1;22342 -1;2\
    6080 -1;26190 -1;26996 -1;27034 -1;24859 -1;24906 -1;27292 -1;27321 -1;27768 -1;27835 -1;2910\
    6 -2;29172 -2;28454 -1;28509 -1;29745 -1;29811 -1;29852 -1;29898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05457 R003.1081;16901 R003.1093;17125 R003.1019;18621 R003.1051;18724 R003.1021;18974 R003.105\
    2;19124 R003.1023;22899 R003.1053;22984 R003.1025;22161 R003.1054;22342 R003.1027;22899 R003.1\
    055;22984 R003.1029;26080 R003.1056;26190 R003.1031;26996 R003.1057;27034 R003.1033;24859 R003\
    .1085;24906 R003.1035;27292 R003.1086;27321 R003.1037;27768 R003.1060;27835 R003.1039;29106 R0\
    03.1061;29172 R003.1041;28454 R003.1062;28509 R003.1043;29106 R003.1063;29172 R003.1045;29745 \
    R003.1064;29811 R003.1047;29852 R003.1065;29898 R003.1049"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05454 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-654027) 16777216, degreeTerms% "05454 1;05457 \
    -1;16901 -1;17125 -1;18621 -1;18724 -1;22161 -1;22342 -1;22899 -2;22984 -2;18974 -1;19124 -1;2\
    6080 -1;26190 -1;26996 -1;27034 -1;24859 -1;24906 -1;27292 -1;27321 -1;28454 -1;28509 -1;2910\
    6 -2;29172 -2;27768 -1;27835 -1;29745 -1;29811 -1;29852 -1;29898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05457 R003.1081;16901 R003.1093;17125 R003.1019;18621 R003.1051;18724 R003.1021;18974 R003.105\
    2;19124 R003.1023;22899 R003.1053;22984 R003.1025;22161 R003.1054;22342 R003.1027;22899 R003.1\
    055;22984 R003.1029;26080 R003.1056;26190 R003.1031;26996 R003.1057;27034 R003.1033;24859 R003\
    .1085;24906 R003.1035;27292 R003.1086;27321 R003.1037;27768 R003.1060;27835 R003.1039;29106 R0\
    03.1061;29172 R003.1041;28454 R003.1062;28509 R003.1043;29106 R003.1063;29172 R003.1045;29745 \
    R003.1064;29811 R003.1047;29852 R003.1065;29898 R003.1049"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05454 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-21976631) 67108864, degreeTerms% "05454 1;\
    05456 -1;17987 -1;18240 -1;18974 -1;19124 -1;22161 -1;22342 -1;22899 -1;22984 -1;24646 -1;\
    25685 -1;26080 -2;26190 -2;26996 -1;27034 -1;27451 -1;27529 -1;27768 -1;27835 -1;28454 -1;\
    28509 -1;29106 -1;29172 -1;29671 -1;29693 -1;29745 -2;29811 -2;29852 -1;29898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05456 R003.1081;17987 R003.1074;18240 R003.1022;18974 R003.1052;19124 R003.1023;22161 R003.106\
    7;22342 R003.1024;22899 R003.1053;22984 R003.1025;24646 R003.1075;25685 R003.1030;26080 R003.1\
    056;26190 R003.1031;26080 R003.1069;26190 R003.1032;26996 R003.1057;27034 R003.1033;27451 R003\
    .1083;27529 R003.1038;27768 R003.1060;27835 R003.1039;28454 R003.1071;28509 R003.1040;29106 R0\
    03.1061;29172 R003.1041;29671 R003.1077;29693 R003.1046;29745 R003.1064;29811 R003.1047;29745 \
    R003.1073;29811 R003.1048;29852 R003.1065;29898 R003.1049"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05454 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-21976631) 67108864, degreeTerms% "05454 1;\
    05456 -1;17987 -1;18240 -1;22161 -1;22342 -1;18974 -1;19124 -1;22899 -1;22984 -1;24646 -1;\
    25685 -1;26080 -2;26190 -2;26996 -1;27034 -1;27451 -1;27529 -1;28454 -1;28509 -1;27768 -1;\
    27835 -1;29106 -1;29172 -1;29671 -1;29693 -1;29745 -2;29811 -2;29852 -1;29898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05456 R003.1081;17987 R003.1074;18240 R003.1022;18974 R003.1052;19124 R003.1023;22161 R003.106\
    7;22342 R003.1024;22899 R003.1053;22984 R003.1025;24646 R003.1075;25685 R003.1030;26080 R003.1\
    056;26190 R003.1031;26080 R003.1069;26190 R003.1032;26996 R003.1057;27034 R003.1033;27451 R003\
    .1083;27529 R003.1038;27768 R003.1060;27835 R003.1039;28454 R003.1071;28509 R003.1040;29106 R0\
    03.1061;29172 R003.1041;29671 R003.1077;29693 R003.1046;29745 R003.1064;29811 R003.1047;29745 \
    R003.1073;29811 R003.1048;29852 R003.1065;29898 R003.1049"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05454 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (5450201) 33554432, degreeTerms% "05454 1;05455 \
    -1;24464 -1;24546 -1;24859 -2;24906 -2;27292 -1;27321 -1;27451 -2;27529 -2;27768 -2;27835 -2;2\
    8454 -2;28509 -2;29106 -2;29172 -2;29671 -1;29693 -1;29745 -2;29811 -2;29852 -1;29898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05455 P003.1112;24464 R003.1080;24546 R003.1034;24859 R003.1085;24906 R003.1035;24859 R003.107\
    0;24906 R003.1036;27292 R003.1086;27321 R003.1037;27451 R003.1083;27529 R003.1038;27768 R003.1\
    060;27835 R003.1039;28454 R003.1071;28509 R003.1040;29106 R003.1061;29172 R003.1041;27451 R003\
    .1079;27529 R003.1042;28454 R003.1062;28509 R003.1043;27768 R003.1072;27835 R003.1044;29106 R0\
    03.1063;29172 R003.1045;29671 R003.1077;29693 R003.1046;29745 R003.1064;29811 R003.1047;29745 \
    R003.1073;29811 R003.1048;29852 R003.1065;29898 R003.1049"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05744


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05459 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-9867231) 67108864, degreeTerms% "05459 1;05\
    465 -1;16342 -1;17126 -1;17127 -1;18726 -1;18241 -1;19125 -1;22343 -1;22985 -1;18238 -1;22\
    344 -1;19127 -1;22988 -1;25684 -1;26191 -1;26194 -1;27035 -1;24547 -1;24907 -1;24909 -1;27\
    322 -1;27530 -1;27836 -1;28510 -1;29173 -1;27533 -1;28511 -1;27839 -1;29174 -1;29694 -1;29\
    812 -1;29813 -1;29899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05465 P003.1112;16342 R003.1018;17126 R003.1019;17127 R003.1020;18726 R003.1021;18241 R003.102\
    2;19125 R003.1023;22343 R003.1024;22985 R003.1025;18238 R003.1026;22344 R003.1027;19127 R003.1\
    028;22988 R003.1029;25684 R003.1094;26191 R003.1031;26194 R003.1032;27035 R003.1033;24547 R003\
    .1034;24907 R003.1035;24909 R003.1036;27322 R003.1037;27530 R003.1038;27836 R003.1039;28510 R0\
    03.1040;29173 R003.1041;27533 R003.1042;28511 R003.1043;27839 R003.1044;29174 R003.1045;29694 \
    R003.1046;29812 R003.1047;29813 R003.1048;29899 R003.1049"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05459 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (330829) 33554432, degreeTerms% "05459 1;0546\
    4 -1;16906 -1;17126 -1;18623 -1;18726 -1;18975 -1;19125 -1;22900 -1;22985 -1;22163 -1;2234\
    4 -1;22902 -1;22988 -1;26081 -1;26191 -1;26997 -1;27035 -1;24861 -1;24907 -1;27294 -1;2732\
    2 -1;27769 -1;27836 -1;29107 -1;29173 -1;28456 -1;28511 -1;29108 -1;29174 -1;29746 -1;2981\
    2 -1;29853 -1;29899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05464 P003.1112;16906 R003.1093;17126 R003.1019;18623 R003.1051;18726 R003.1021;18975 R003.105\
    2;19125 R003.1023;22900 R003.1053;22985 R003.1025;22163 R003.1054;22344 R003.1027;22902 R003.1\
    055;22988 R003.1029;26081 R003.1056;26191 R003.1031;26997 R003.1057;27035 R003.1033;24861 R003\
    .1085;24907 R003.1035;27294 R003.1086;27322 R003.1037;27769 R003.1060;27836 R003.1039;29107 R0\
    03.1061;29173 R003.1041;28456 R003.1062;28511 R003.1043;29108 R003.1063;29174 R003.1045;29746 \
    R003.1064;29812 R003.1047;29853 R003.1065;29899 R003.1049"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05459 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1604403) 67108864, degreeTerms% "05459 1;05463 -\
    1;16910 -1;17127 -1;18623 -1;18726 -1;22162 -1;22343 -1;22900 -1;22985 -1;18976 -1;19127 -1;22\
    902 -1;22988 -1;26084 -1;26194 -1;26997 -1;27035 -1;24862 -1;24909 -1;27294 -1;27322 -1;28455 \
    -1;28510 -1;29107 -1;29173 -1;27772 -1;27839 -1;29108 -1;29174 -1;29747 -1;29813 -1;29853 -1;2\
    9899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05463 P003.1112;16910 R003.1066;17127 R003.1020;18623 R003.1051;18726 R003.1021;22162 R003.106\
    7;22343 R003.1024;22900 R003.1053;22985 R003.1025;18976 R003.1068;19127 R003.1028;22902 R003.1\
    055;22988 R003.1029;26084 R003.1069;26194 R003.1032;26997 R003.1057;27035 R003.1033;24862 R003\
    .1070;24909 R003.1036;27294 R003.1086;27322 R003.1037;28455 R003.1071;28510 R003.1040;29107 R0\
    03.1061;29173 R003.1041;27772 R003.1072;27839 R003.1044;29108 R003.1063;29174 R003.1045;29747 \
    R003.1073;29813 R003.1048;29853 R003.1065;29899 R003.1049"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05459 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-15813751) 67108864, degreeTerms% "05459 1;0\
    5462 -1;17988 -1;18241 -1;18975 -1;19125 -1;22162 -1;22343 -1;22900 -1;22985 -1;24639 -1;2\
    5684 -1;26081 -1;26191 -1;26084 -1;26194 -1;26997 -1;27035 -1;27452 -1;27530 -1;27769 -1;2\
    7836 -1;28455 -1;28510 -1;29107 -1;29173 -1;29672 -1;29694 -1;29746 -1;29812 -1;29747 -1;2\
    9813 -1;29853 -1;29899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05462 P003.1112;17988 R003.1074;18241 R003.1022;18975 R003.1052;19125 R003.1023;22162 R003.106\
    7;22343 R003.1024;22900 R003.1053;22985 R003.1025;24639 R003.1095;25684 R003.1094;26081 R003.1\
    056;26191 R003.1031;26084 R003.1069;26194 R003.1032;26997 R003.1057;27035 R003.1033;27452 R003\
    .1083;27530 R003.1038;27769 R003.1060;27836 R003.1039;28455 R003.1071;28510 R003.1040;29107 R0\
    03.1061;29173 R003.1041;29672 R003.1077;29694 R003.1046;29746 R003.1064;29812 R003.1047;29747 \
    R003.1073;29813 R003.1048;29853 R003.1065;29899 R003.1049"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05459 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1281757) 8388608, degreeTerms% "05459 1;05461 -\
    1;17982 -1;18238 -1;22163 -1;22344 -1;18976 -1;19127 -1;22902 -1;22988 -1;24639 -1;25684 -1;26\
    081 -1;26191 -1;26084 -1;26194 -1;26997 -1;27035 -1;27455 -1;27533 -1;28456 -1;28511 -1;27772 \
    -1;27839 -1;29108 -1;29174 -1;29672 -1;29694 -1;29746 -1;29812 -1;29747 -1;29813 -1;29853 -1;2\
    9899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05461 P003.1112;17982 R003.1096;18238 R003.1026;22163 R003.1054;22344 R003.1027;18976 R003.106\
    8;19127 R003.1028;22902 R003.1055;22988 R003.1029;24639 R003.1095;25684 R003.1094;26081 R003.1\
    056;26191 R003.1031;26084 R003.1069;26194 R003.1032;26997 R003.1057;27035 R003.1033;27455 R003\
    .1079;27533 R003.1042;28456 R003.1062;28511 R003.1043;27772 R003.1072;27839 R003.1044;29108 R0\
    03.1063;29174 R003.1045;29672 R003.1077;29694 R003.1046;29746 R003.1064;29812 R003.1047;29747 \
    R003.1073;29813 R003.1048;29853 R003.1065;29899 R003.1049"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05459 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-982131) 33554432, degreeTerms% "05459 1;05460 -\
    1;24465 -1;24547 -1;24861 -1;24907 -1;24862 -1;24909 -1;27294 -1;27322 -1;27452 -1;27530 -1;27\
    769 -1;27836 -1;28455 -1;28510 -1;29107 -1;29173 -1;27455 -1;27533 -1;28456 -1;28511 -1;27772 \
    -1;27839 -1;29108 -1;29174 -1;29672 -1;29694 -1;29746 -1;29812 -1;29747 -1;29813 -1;29853 -1;2\
    9899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05460 P003.1112;24465 R003.1080;24547 R003.1034;24861 R003.1085;24907 R003.1035;24862 R003.107\
    0;24909 R003.1036;27294 R003.1086;27322 R003.1037;27452 R003.1083;27530 R003.1038;27769 R003.1\
    060;27836 R003.1039;28455 R003.1071;28510 R003.1040;29107 R003.1061;29173 R003.1041;27455 R003\
    .1079;27533 R003.1042;28456 R003.1062;28511 R003.1043;27772 R003.1072;27839 R003.1044;29108 R0\
    03.1063;29174 R003.1045;29672 R003.1077;29694 R003.1046;29746 R003.1064;29812 R003.1047;29747 \
    R003.1073;29813 R003.1048;29853 R003.1065;29899 R003.1049"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02521 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1486641) 67108864, degreeTerms% "02521 1;02524 -\
    1;05470 -1;07568 -2;10358 -1;09606 -2;10312 -2;12799 -2;13524 -2;12820 -1;13569 -2;14637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02524 P003.1128;05470 P003.1129;07568 P003.1113;09606 P003.1130;10312 P003.1115;07568 P003.113\
    1;10358 P003.1117;12799 P003.1132;13524 P003.1119;09606 P003.1133;12799 P003.1121;12820 R003.1\
    097;13569 P003.1123;10312 P003.1135;13524 P003.1125;13569 P003.1136;14637 P003.1127"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02521 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (389681) 67108864, degreeTerms% "02521 1;0252\
    3 -1;05414 -1;07568 -1;09511 -1;10358 -1;07598 -1;10312 -1;12751 -2;13524 -2;09537 -1;1279\
    9 -1;10401 -1;13569 -1;13619 -1;14637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02523 P003.1111;05414 P003.1112;07568 P003.1113;07598 P003.1114;10312 P003.1115;09511 P003.111\
    6;10358 P003.1117;12751 P003.1118;13524 P003.1119;09537 P003.1120;12799 P003.1121;10401 P003.1\
    122;13569 P003.1123;12751 P003.1124;13524 P003.1125;13619 P003.1126;14637 P003.1127"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02521 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (389681) 67108864, degreeTerms% "02521 1;0252\
    3 -1;05414 -1;07568 -1;09511 -1;10358 -1;09537 -1;12799 -1;12751 -2;13524 -2;07598 -1;1031\
    2 -1;10401 -1;13569 -1;13619 -1;14637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02523 P003.1111;05414 P003.1112;07568 P003.1113;07598 P003.1114;10312 P003.1115;09511 P003.111\
    6;10358 P003.1117;12751 P003.1118;13524 P003.1119;09537 P003.1120;12799 P003.1121;10401 P003.1\
    122;13569 P003.1123;12751 P003.1124;13524 P003.1125;13619 P003.1126;14637 P003.1127"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02521 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (104827) 16777216, degreeTerms% "02521 1;0252\
    2 -1;05481 -1;09606 -1;07598 -1;10312 -1;09537 -1;12799 -1;12751 -1;13524 -1;07624 -1;1282\
    0 -1;10401 -2;13569 -2;13619 -1;14637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02522 P003.1111;05481 P003.1137;07598 P003.1114;09606 P003.1130;10312 P003.1115;09537 P003.113\
    8;12751 P003.1118;12799 P003.1132;13524 P003.1119;07624 R003.1098;10401 P003.1122;12820 R003.1\
    097;13569 P003.1123;10401 P003.1140;13619 P003.1126;13569 P003.1136;14637 P003.1127"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02521 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (104827) 16777216, degreeTerms% "02521 1;02522 -\
    1;05481 -1;09606 -1;09537 -1;12799 -1;07598 -1;10312 -1;12751 -1;13524 -1;07624 -1;12820 -1;10\
    401 -2;13569 -2;13619 -1;14637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02522 P003.1111;05481 P003.1137;07598 P003.1114;09606 P003.1130;10312 P003.1115;09537 P003.113\
    8;12751 P003.1118;12799 P003.1132;13524 P003.1119;07624 R003.1098;10401 P003.1122;12820 R003.1\
    097;13569 P003.1123;10401 P003.1140;13619 P003.1126;13569 P003.1136;14637 P003.1127"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05466 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3334699) 67108864, degreeTerms% "05466 1;0\
    5470 -1;16343 -1;17128 -2;18727 -1;18249 -2;19133 -2;22346 -2;22995 -2;25694 -1;26201 -2;2\
    7048 -1;24555 -1;24921 -2;27332 -1;27540 -2;27853 -2;28527 -2;29197 -2;29695 -1;29814 -2;2\
    9900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05470 P003.1112;16343 R003.1018;17128 R003.1019;17128 R003.1020;18727 R003.1021;18249 R003.102\
    2;19133 R003.1023;22346 R003.1024;22995 R003.1025;18249 R003.1026;22346 R003.1027;19133 R003.1\
    028;22995 R003.1029;25694 R003.1030;26201 R003.1031;26201 R003.1032;27048 R003.1033;24555 R003\
    .1034;24921 R003.1035;24921 R003.1036;27332 R003.1037;27540 R003.1038;27853 R003.1039;28527 R0\
    03.1040;29197 R003.1041;27540 R003.1042;28527 R003.1043;27853 R003.1044;29197 R003.1045;29695 \
    R003.1046;29814 R003.1047;29814 R003.1048;29900 R003.1049"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05466 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-587685) 16777216, degreeTerms% "05466 1;05469 \
    -1;16896 -1;17128 -1;18624 -1;18727 -1;18977 -1;19133 -1;22903 -2;22995 -2;22166 -1;22346 -1;2\
    6091 -1;26201 -1;27010 -1;27048 -1;24856 -1;24921 -1;27296 -1;27332 -1;27766 -1;27853 -1;2913\
    1 -2;29197 -2;28472 -1;28527 -1;29748 -1;29814 -1;29854 -1;29900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05469 R003.1081;16896 R003.1093;17128 R003.1019;18624 R003.1051;18727 R003.1021;18977 R003.105\
    2;19133 R003.1023;22903 R003.1053;22995 R003.1025;22166 R003.1054;22346 R003.1027;22903 R003.1\
    055;22995 R003.1029;26091 R003.1056;26201 R003.1031;27010 R003.1057;27048 R003.1033;24856 R003\
    .1099;24921 R003.1035;27296 R003.1086;27332 R003.1037;27766 R003.1100;27853 R003.1039;29131 R0\
    03.1061;29197 R003.1041;28472 R003.1062;28527 R003.1043;29131 R003.1063;29197 R003.1045;29748 \
    R003.1064;29814 R003.1047;29854 R003.1065;29900 R003.1049"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05466 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-587685) 16777216, degreeTerms% "05466 1;05469 \
    -1;16896 -1;17128 -1;18624 -1;18727 -1;22166 -1;22346 -1;22903 -2;22995 -2;18977 -1;19133 -1;2\
    6091 -1;26201 -1;27010 -1;27048 -1;24856 -1;24921 -1;27296 -1;27332 -1;28472 -1;28527 -1;2913\
    1 -2;29197 -2;27766 -1;27853 -1;29748 -1;29814 -1;29854 -1;29900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05469 R003.1081;16896 R003.1093;17128 R003.1019;18624 R003.1051;18727 R003.1021;18977 R003.105\
    2;19133 R003.1023;22903 R003.1053;22995 R003.1025;22166 R003.1054;22346 R003.1027;22903 R003.1\
    055;22995 R003.1029;26091 R003.1056;26201 R003.1031;27010 R003.1057;27048 R003.1033;24856 R003\
    .1099;24921 R003.1035;27296 R003.1086;27332 R003.1037;27766 R003.1100;27853 R003.1039;29131 R0\
    03.1061;29197 R003.1041;28472 R003.1062;28527 R003.1043;29131 R003.1063;29197 R003.1045;29748 \
    R003.1064;29814 R003.1047;29854 R003.1065;29900 R003.1049"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05466 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-5463745) 67108864, degreeTerms% "05466 1;0\
    5468 -1;17989 -1;18249 -1;18977 -1;19133 -1;22166 -1;22346 -1;22903 -1;22995 -1;24647 -1;2\
    5694 -1;26091 -2;26201 -2;27010 -1;27048 -1;27461 -1;27540 -1;27766 -1;27853 -1;28472 -1;2\
    8527 -1;29131 -1;29197 -1;29673 -1;29695 -1;29748 -2;29814 -2;29854 -1;29900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05468 R003.1081;17989 R003.1074;18249 R003.1022;18977 R003.1052;19133 R003.1023;22166 R003.106\
    7;22346 R003.1024;22903 R003.1053;22995 R003.1025;24647 R003.1075;25694 R003.1030;26091 R003.1\
    056;26201 R003.1031;26091 R003.1069;26201 R003.1032;27010 R003.1057;27048 R003.1033;27461 R003\
    .1083;27540 R003.1038;27766 R003.1100;27853 R003.1039;28472 R003.1071;28527 R003.1040;29131 R0\
    03.1061;29197 R003.1041;29673 R003.1077;29695 R003.1046;29748 R003.1064;29814 R003.1047;29748 \
    R003.1073;29814 R003.1048;29854 R003.1065;29900 R003.1049"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05466 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-5463745) 67108864, degreeTerms% "05466 1;0\
    5468 -1;17989 -1;18249 -1;22166 -1;22346 -1;18977 -1;19133 -1;22903 -1;22995 -1;24647 -1;2\
    5694 -1;26091 -2;26201 -2;27010 -1;27048 -1;27461 -1;27540 -1;28472 -1;28527 -1;27766 -1;2\
    7853 -1;29131 -1;29197 -1;29673 -1;29695 -1;29748 -2;29814 -2;29854 -1;29900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05468 R003.1081;17989 R003.1074;18249 R003.1022;18977 R003.1052;19133 R003.1023;22166 R003.106\
    7;22346 R003.1024;22903 R003.1053;22995 R003.1025;24647 R003.1075;25694 R003.1030;26091 R003.1\
    056;26201 R003.1031;26091 R003.1069;26201 R003.1032;27010 R003.1057;27048 R003.1033;27461 R003\
    .1083;27540 R003.1038;27766 R003.1100;27853 R003.1039;28472 R003.1071;28527 R003.1040;29131 R0\
    03.1061;29197 R003.1041;29673 R003.1077;29695 R003.1046;29748 R003.1064;29814 R003.1047;29748 \
    R003.1073;29814 R003.1048;29854 R003.1065;29900 R003.1049"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05744
end
end
end

/- ENReplay.Batches.Degree.B0090 -/
section
/- ENReplay.Batches.Degree.B0090 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows05760


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05466 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-411843) 4194304, degreeTerms% "05466 1;0546\
    7 -1;24473 -1;24555 -1;24856 -2;24921 -2;27296 -1;27332 -1;27461 -2;27540 -2;27766 -2;2785\
    3 -2;28472 -2;28527 -2;29131 -2;29197 -2;29673 -1;29695 -1;29748 -2;29814 -2;29854 -1;2990\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05467 P003.1112;24473 R003.1080;24555 R003.1034;24856 R003.1099;24921 R003.1035;24856 R003.108\
    8;24921 R003.1036;27296 R003.1086;27332 R003.1037;27461 R003.1083;27540 R003.1038;27766 R003.1\
    100;27853 R003.1039;28472 R003.1071;28527 R003.1040;29131 R003.1061;29197 R003.1041;27461 R003\
    .1079;27540 R003.1042;28472 R003.1062;28527 R003.1043;27766 R003.1089;27853 R003.1044;29131 R0\
    03.1063;29197 R003.1045;29673 R003.1077;29695 R003.1046;29748 R003.1064;29814 R003.1047;29748 \
    R003.1073;29814 R003.1048;29854 R003.1065;29900 R003.1049"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02530 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-460109) 16777216, degreeTerms% "02530 1;02533 -\
    1;05477 -1;07575 -1;07592 -1;10372 -1;09611 -1;10317 -1;12809 -1;13531 -1;09572 -1;12763 -1;10\
    352 -1;13564 -1;12808 -1;13529 -1;13575 -1;14641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02533 P003.1128;05477 P003.1137;07575 P003.1114;09611 P003.1130;10317 P003.1115;09572 P003.113\
    8;12763 P003.1118;12808 R003.1101;13529 P003.1119;07592 R003.1092;10372 P003.1122;12809 P003.1\
    144;13531 P003.1123;10352 P003.1147;13564 P003.1141;13575 P003.1136;14641 P003.1127"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02530 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (706597) 16777216, degreeTerms% "02530 1;0253\
    7 -1;05419 -1;07575 -1;09517 -1;10372 -1;07574 -1;10317 -1;12764 -1;13531 -1;09516 -1;1276\
    3 -1;12781 -1;13564 -1;10368 -1;13529 -1;13560 -1;14641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02537 P003.1128;05419 P003.1112;07574 P003.1113;07575 P003.1114;10317 P003.1115;09516 P003.111\
    6;10368 P003.1117;12763 P003.1118;13529 P003.1119;09517 P003.1120;12764 P003.1121;10372 P003.1\
    122;13531 P003.1123;12781 P003.1124;13560 P003.1125;13564 P003.1141;14641 P003.1127"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02530 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (44575) 2097152, degreeTerms% "02530 1;02531 -1;0\
    5447 -1;07592 -1;09517 -1;10372 -1;09570 -1;12809 -1;12764 -1;13531 -1;07610 -1;10352 -1;1278\
    1 -1;13564 -1;10348 -1;13575 -1;13560 -1;14641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02531 P003.1128;05447 P003.1153;09517 P003.1120;09570 P003.1143;12764 P003.1121;07592 R003.109\
    2;10372 P003.1122;12809 P003.1144;13531 P003.1123;07610 P003.1146;12781 P003.1124;10348 P003.1\
    135;13560 P003.1125;10352 P003.1147;13564 P003.1141;13575 P003.1136;14641 P003.1127"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02530 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-11080267) 67108864, degreeTerms% "02530 1;0\
    2534 -1;05474 -1;09611 -1;07574 -1;10317 -1;09570 -1;12809 -1;12764 -1;13531 -1;07589 -1;1\
    2808 -1;10368 -1;13529 -1;10348 -1;13575 -1;13560 -1;14641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02534 P003.1128;05474 P003.1129;07574 P003.1113;09611 P003.1130;10317 P003.1115;07589 R003.110\
    2;10368 P003.1117;12808 R003.1101;13529 P003.1119;09570 P003.1143;12764 P003.1121;12809 P003.1\
    144;13531 P003.1123;10348 P003.1135;13560 P003.1125;13575 P003.1136;14641 P003.1127"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02530 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-6549821) 67108864, degreeTerms% "02530 1;02532 \
    -1;05444 -1;09572 -1;09516 -1;12763 -1;07610 -1;10352 -1;12781 -1;13564 -1;07589 -1;12808 -1;1\
    0368 -1;13529 -1;10348 -1;13575 -1;13560 -1;14641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02532 P003.1128;05444 P003.1145;09516 P003.1116;07589 R003.1102;10368 P003.1117;09572 P003.113\
    8;12763 P003.1118;12808 R003.1101;13529 P003.1119;07610 P003.1146;12781 P003.1124;10348 P003.1\
    135;13560 P003.1125;10352 P003.1147;13564 P003.1141;13575 P003.1136;14641 P003.1127"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05471 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (479) 8192, degreeTerms% "05471 1;05477 -1;16344 \
    -1;17129 -1;17130 -1;18729 -1;18250 -1;19134 -1;22347 -1;22996 -1;18244 -1;22348 -1;19136 -1;2\
    2999 -1;25693 -1;26202 -1;26205 -1;27049 -1;24556 -1;24922 -1;24924 -1;27333 -1;27541 -1;2785\
    4 -1;28528 -1;29198 -1;27544 -1;28529 -1;27857 -1;29199 -1;29696 -1;29815 -1;29816 -1;29901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05477 P003.1112;16344 R003.1018;17129 R003.1019;17130 R003.1020;18729 R003.1021;18250 R003.102\
    2;19134 R003.1023;22347 R003.1024;22996 R003.1025;18244 R003.1026;22348 R003.1027;19136 R003.1\
    028;22999 R003.1029;25693 R003.1094;26202 R003.1031;26205 R003.1032;27049 R003.1033;24556 R003\
    .1034;24922 R003.1035;24924 R003.1036;27333 R003.1037;27541 R003.1038;27854 R003.1039;28528 R0\
    03.1040;29198 R003.1041;27544 R003.1042;28529 R003.1043;27857 R003.1044;29199 R003.1045;29696 \
    R003.1046;29815 R003.1047;29816 R003.1048;29901 R003.1049"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05471 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (463091) 16777216, degreeTerms% "05471 1;0547\
    6 -1;16897 -1;17129 -1;18626 -1;18729 -1;18979 -1;19134 -1;22905 -1;22996 -1;22168 -1;2234\
    8 -1;22907 -1;22999 -1;26092 -1;26202 -1;27011 -1;27049 -1;24858 -1;24922 -1;27298 -1;2733\
    3 -1;27767 -1;27854 -1;29132 -1;29198 -1;28474 -1;28529 -1;29133 -1;29199 -1;29749 -1;2981\
    5 -1;29855 -1;29901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05476 P003.1112;16897 R003.1093;17129 R003.1019;18626 R003.1051;18729 R003.1021;18979 R003.105\
    2;19134 R003.1023;22905 R003.1053;22996 R003.1025;22168 R003.1054;22348 R003.1027;22907 R003.1\
    055;22999 R003.1029;26092 R003.1056;26202 R003.1031;27011 R003.1057;27049 R003.1033;24858 R003\
    .1099;24922 R003.1035;27298 R003.1086;27333 R003.1037;27767 R003.1100;27854 R003.1039;29132 R0\
    03.1061;29198 R003.1041;28474 R003.1062;28529 R003.1043;29133 R003.1063;29199 R003.1045;29749 \
    R003.1064;29815 R003.1047;29855 R003.1065;29901 R003.1049"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05471 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2206203) 67108864, degreeTerms% "05471 1;05\
    475 -1;16902 -1;17130 -1;18626 -1;18729 -1;22167 -1;22347 -1;22905 -1;22996 -1;18980 -1;19\
    136 -1;22907 -1;22999 -1;26095 -1;26205 -1;27011 -1;27049 -1;24863 -1;24924 -1;27298 -1;27\
    333 -1;28473 -1;28528 -1;29132 -1;29198 -1;27771 -1;27857 -1;29133 -1;29199 -1;29750 -1;29\
    816 -1;29855 -1;29901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05475 P003.1112;16902 R003.1087;17130 R003.1020;18626 R003.1051;18729 R003.1021;22167 R003.106\
    7;22347 R003.1024;22905 R003.1053;22996 R003.1025;18980 R003.1068;19136 R003.1028;22907 R003.1\
    055;22999 R003.1029;26095 R003.1069;26205 R003.1032;27011 R003.1057;27049 R003.1033;24863 R003\
    .1088;24924 R003.1036;27298 R003.1086;27333 R003.1037;28473 R003.1071;28528 R003.1040;29132 R0\
    03.1061;29198 R003.1041;27771 R003.1089;27857 R003.1044;29133 R003.1063;29199 R003.1045;29750 \
    R003.1073;29816 R003.1048;29855 R003.1065;29901 R003.1049"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05471 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3845165) 67108864, degreeTerms% "05471 1;05\
    474 -1;17990 -1;18250 -1;18979 -1;19134 -1;22167 -1;22347 -1;22905 -1;22996 -1;24640 -1;25\
    693 -1;26092 -1;26202 -1;26095 -1;26205 -1;27011 -1;27049 -1;27462 -1;27541 -1;27767 -1;27\
    854 -1;28473 -1;28528 -1;29132 -1;29198 -1;29674 -1;29696 -1;29749 -1;29815 -1;29750 -1;29\
    816 -1;29855 -1;29901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05474 P003.1112;17990 R003.1074;18250 R003.1022;18979 R003.1052;19134 R003.1023;22167 R003.106\
    7;22347 R003.1024;22905 R003.1053;22996 R003.1025;24640 R003.1095;25693 R003.1094;26092 R003.1\
    056;26202 R003.1031;26095 R003.1069;26205 R003.1032;27011 R003.1057;27049 R003.1033;27462 R003\
    .1076;27541 R003.1038;27767 R003.1100;27854 R003.1039;28473 R003.1071;28528 R003.1040;29132 R0\
    03.1061;29198 R003.1041;29674 R003.1077;29696 R003.1046;29749 R003.1064;29815 R003.1047;29750 \
    R003.1073;29816 R003.1048;29855 R003.1065;29901 R003.1049"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05471 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-995619) 8388608, degreeTerms% "05471 1;05473 -\
    1;17984 -1;18244 -1;22168 -1;22348 -1;18980 -1;19136 -1;22907 -1;22999 -1;24640 -1;25693 -1;26\
    092 -1;26202 -1;26095 -1;26205 -1;27011 -1;27049 -1;27458 -1;27544 -1;28474 -1;28529 -1;27771 \
    -1;27857 -1;29133 -1;29199 -1;29674 -1;29696 -1;29749 -1;29815 -1;29750 -1;29816 -1;29855 -1;2\
    9901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05473 P003.1112;17984 R003.1096;18244 R003.1026;22168 R003.1054;22348 R003.1027;18980 R003.106\
    8;19136 R003.1028;22907 R003.1055;22999 R003.1029;24640 R003.1095;25693 R003.1094;26092 R003.1\
    056;26202 R003.1031;26095 R003.1069;26205 R003.1032;27011 R003.1057;27049 R003.1033;27458 R003\
    .1091;27544 R003.1042;28474 R003.1062;28529 R003.1043;27771 R003.1089;27857 R003.1044;29133 R0\
    03.1063;29199 R003.1045;29674 R003.1077;29696 R003.1046;29749 R003.1064;29815 R003.1047;29750 \
    R003.1073;29816 R003.1048;29855 R003.1065;29901 R003.1049"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05471 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (5216095) 67108864, degreeTerms% "05471 1;05\
    472 -1;24474 -1;24556 -1;24858 -1;24922 -1;24863 -1;24924 -1;27298 -1;27333 -1;27462 -1;27\
    541 -1;27767 -1;27854 -1;28473 -1;28528 -1;29132 -1;29198 -1;27458 -1;27544 -1;28474 -1;28\
    529 -1;27771 -1;27857 -1;29133 -1;29199 -1;29674 -1;29696 -1;29749 -1;29815 -1;29750 -1;29\
    816 -1;29855 -1;29901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05472 P003.1112;24474 R003.1080;24556 R003.1034;24858 R003.1099;24922 R003.1035;24863 R003.108\
    8;24924 R003.1036;27298 R003.1086;27333 R003.1037;27462 R003.1076;27541 R003.1038;27767 R003.1\
    100;27854 R003.1039;28473 R003.1071;28528 R003.1040;29132 R003.1061;29198 R003.1041;27458 R003\
    .1091;27544 R003.1042;28474 R003.1062;28529 R003.1043;27771 R003.1089;27857 R003.1044;29133 R0\
    03.1063;29199 R003.1045;29674 R003.1077;29696 R003.1046;29749 R003.1064;29815 R003.1047;29750 \
    R003.1073;29816 R003.1048;29855 R003.1065;29901 R003.1049"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02514 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2416539) 67108864, degreeTerms% "02514 1;0\
    2515 -1;05484 -1;07599 -1;07626 -1;10405 -1;09605 -1;10311 -1;12821 -1;13571 -1;09539 -1;1\
    2750 -1;10403 -1;13622 -1;12798 -1;13522 -1;13568 -1;14635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02515 P003.1128;05484 R003.1017;09539 P003.1120;09605 P003.1133;12798 R003.1103;07626 P003.113\
    9;10403 P003.1122;12821 P003.1134;13568 P003.1123;07599 P003.1146;12750 P003.1124;10311 P003.1\
    135;13522 P003.1125;10405 P003.1140;13622 P003.1126;13571 P003.1136;14635 P003.1127"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02514 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (910875) 16777216, degreeTerms% "02514 1;02517 -\
    1;05413 -1;07599 -1;09538 -1;10405 -1;07567 -1;10311 -1;12800 -1;13571 -1;09510 -1;12750 -1;12\
    747 -1;13622 -1;10355 -1;13522 -1;13520 -1;14635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02517 P003.1128;05413 P003.1145;09510 P003.1116;07567 P003.1131;10355 P003.1117;09538 P003.113\
    8;12747 P003.1118;12800 P003.1132;13520 P003.1119;07599 P003.1146;12750 P003.1124;10311 P003.1\
    135;13522 P003.1125;10405 P003.1140;13622 P003.1126;13571 P003.1136;14635 P003.1127"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02514 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (486779) 33554432, degreeTerms% "02514 1;02519 -\
    1;05482 -1;07626 -1;09538 -1;10405 -1;09602 -1;12821 -1;12800 -1;13571 -1;07597 -1;10403 -1;12\
    747 -1;13622 -1;10308 -1;13568 -1;13520 -1;14635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02519 P003.1128;05482 P003.1137;07597 P003.1114;09602 P003.1130;10308 P003.1115;09538 P003.113\
    8;12747 P003.1118;12800 P003.1132;13520 P003.1119;07626 P003.1139;10403 P003.1122;12821 P003.1\
    134;13568 P003.1123;10405 P003.1140;13622 P003.1126;13571 P003.1136;14635 P003.1127"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02514 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3109649) 33554432, degreeTerms% "02514 1;0\
    2522 -1;05468 -1;09605 -1;07567 -1;10311 -1;09602 -1;12821 -1;12800 -1;13571 -1;07565 -1;1\
    2798 -1;10355 -1;13522 -1;10308 -1;13568 -1;13520 -1;14635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02522 P003.1128;05468 P003.1129;07565 R003.1104;09602 P003.1130;10308 P003.1115;07567 P003.113\
    1;10355 P003.1117;12800 P003.1132;13520 P003.1119;09605 P003.1133;12798 R003.1103;12821 P003.1\
    134;13568 P003.1123;10311 P003.1135;13522 P003.1125;13571 P003.1136;14635 P003.1127"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05776


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02514 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-143079) 2097152, degreeTerms% "02514 1;0252\
    0 -1;05411 -1;09539 -1;09510 -1;12750 -1;07597 -1;10403 -1;12747 -1;13622 -1;07565 -1;1279\
    8 -1;10355 -1;13522 -1;10308 -1;13568 -1;13520 -1;14635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02520 P003.1111;05411 P003.1112;07565 R003.1104;07597 P003.1114;10308 P003.1115;09510 P003.111\
    6;10355 P003.1117;12747 P003.1118;13520 P003.1119;09539 P003.1120;12798 R003.1103;10403 P003.1\
    122;13568 P003.1123;12750 P003.1124;13522 P003.1125;13622 P003.1126;14635 P003.1127"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05478 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1376053) 33554432, degreeTerms% "05478 1;05\
    484 -1;16345 -1;17131 -1;17134 -1;18734 -1;18251 -1;19137 -1;22350 -1;23000 -1;18242 -1;22\
    353 -1;19142 -1;23009 -1;25691 -1;26206 -1;26215 -1;27050 -1;24558 -1;24925 -1;24930 -1;27\
    334 -1;27545 -1;27858 -1;28530 -1;29200 -1;27554 -1;28532 -1;27867 -1;29202 -1;29697 -1;29\
    817 -1;29819 -1;29902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05484 P003.1112;16345 R003.1018;17131 R003.1019;17134 R003.1020;18734 R003.1021;18251 R003.102\
    2;19137 R003.1023;22350 R003.1024;23000 R003.1025;18242 R003.1026;22353 R003.1027;19142 R003.1\
    028;23009 R003.1029;25691 R003.1094;26206 R003.1031;26215 R003.1032;27050 R003.1033;24558 R003\
    .1034;24925 R003.1035;24930 R003.1036;27334 R003.1037;27545 R003.1038;27858 R003.1039;28530 R0\
    03.1040;29200 R003.1041;27554 R003.1042;28532 R003.1043;27867 R003.1044;29202 R003.1045;29697 \
    R003.1046;29817 R003.1047;29819 R003.1048;29902 R003.1049"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05478 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (29305) 67108864, degreeTerms% "05478 1;0548\
    3 -1;16903 -1;17131 -1;18631 -1;18734 -1;18982 -1;19137 -1;22909 -1;23000 -1;22175 -1;2235\
    3 -1;22914 -1;23009 -1;26096 -1;26206 -1;27012 -1;27050 -1;24864 -1;24925 -1;27300 -1;2733\
    4 -1;27773 -1;27858 -1;29134 -1;29200 -1;28477 -1;28532 -1;29136 -1;29202 -1;29751 -1;2981\
    7 -1;29856 -1;29902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05483 P003.1112;16903 R003.1093;17131 R003.1019;18631 R003.1051;18734 R003.1021;18982 R003.105\
    2;19137 R003.1023;22909 R003.1053;23000 R003.1025;22175 R003.1054;22353 R003.1027;22914 R003.1\
    055;23009 R003.1029;26096 R003.1056;26206 R003.1031;27012 R003.1057;27050 R003.1033;24864 R003\
    .1099;24925 R003.1035;27300 R003.1086;27334 R003.1037;27773 R003.1100;27858 R003.1039;29134 R0\
    03.1061;29200 R003.1041;28477 R003.1062;28532 R003.1043;29136 R003.1063;29202 R003.1045;29751 \
    R003.1064;29817 R003.1047;29856 R003.1065;29902 R003.1049"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05478 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1146395) 33554432, degreeTerms% "05478 1;05482 -\
    1;16911 -1;17134 -1;18631 -1;18734 -1;22171 -1;22350 -1;22909 -1;23000 -1;18984 -1;19142 -1;22\
    914 -1;23009 -1;26105 -1;26215 -1;27012 -1;27050 -1;24867 -1;24930 -1;27300 -1;27334 -1;28475 \
    -1;28530 -1;29134 -1;29200 -1;27780 -1;27867 -1;29136 -1;29202 -1;29753 -1;29819 -1;29856 -1;2\
    9902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05482 P003.1112;16911 R003.1066;17134 R003.1020;18631 R003.1051;18734 R003.1021;22171 R003.106\
    7;22350 R003.1024;22909 R003.1053;23000 R003.1025;18984 R003.1068;19142 R003.1028;22914 R003.1\
    055;23009 R003.1029;26105 R003.1069;26215 R003.1032;27012 R003.1057;27050 R003.1033;24867 R003\
    .1070;24930 R003.1036;27300 R003.1086;27334 R003.1037;28475 R003.1071;28530 R003.1040;29134 R0\
    03.1061;29200 R003.1041;27780 R003.1089;27867 R003.1044;29136 R003.1063;29202 R003.1045;29753 \
    R003.1073;29819 R003.1048;29856 R003.1065;29902 R003.1049"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05478 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-5935569) 33554432, degreeTerms% "05478 1;05\
    481 -1;17989 -1;18251 -1;18982 -1;19137 -1;22171 -1;22350 -1;22909 -1;23000 -1;24635 -1;25\
    691 -1;26096 -1;26206 -1;26105 -1;26215 -1;27012 -1;27050 -1;27461 -1;27545 -1;27773 -1;27\
    858 -1;28475 -1;28530 -1;29134 -1;29200 -1;29675 -1;29697 -1;29751 -1;29817 -1;29753 -1;29\
    819 -1;29856 -1;29902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05481 P003.1112;17989 R003.1090;18251 R003.1022;18982 R003.1052;19137 R003.1023;22171 R003.106\
    7;22350 R003.1024;22909 R003.1053;23000 R003.1025;24635 R003.1095;25691 R003.1094;26096 R003.1\
    056;26206 R003.1031;26105 R003.1069;26215 R003.1032;27012 R003.1057;27050 R003.1033;27461 R003\
    .1076;27545 R003.1038;27773 R003.1100;27858 R003.1039;28475 R003.1071;28530 R003.1040;29134 R0\
    03.1061;29200 R003.1041;29675 R003.1077;29697 R003.1046;29751 R003.1064;29817 R003.1047;29753 \
    R003.1073;29819 R003.1048;29856 R003.1065;29902 R003.1049"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05478 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1147009) 67108864, degreeTerms% "05478 1;05\
    480 -1;17979 -1;18242 -1;22175 -1;22353 -1;18984 -1;19142 -1;22914 -1;23009 -1;24635 -1;25\
    691 -1;26096 -1;26206 -1;26105 -1;26215 -1;27012 -1;27050 -1;27456 -1;27554 -1;28477 -1;28\
    532 -1;27780 -1;27867 -1;29136 -1;29202 -1;29675 -1;29697 -1;29751 -1;29817 -1;29753 -1;29\
    819 -1;29856 -1;29902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05480 P003.1112;17979 R003.1096;18242 R003.1026;22175 R003.1054;22353 R003.1027;18984 R003.106\
    8;19142 R003.1028;22914 R003.1055;23009 R003.1029;24635 R003.1095;25691 R003.1094;26096 R003.1\
    056;26206 R003.1031;26105 R003.1069;26215 R003.1032;27012 R003.1057;27050 R003.1033;27456 R003\
    .1091;27554 R003.1042;28477 R003.1062;28532 R003.1043;27780 R003.1089;27867 R003.1044;29136 R0\
    03.1063;29202 R003.1045;29675 R003.1077;29697 R003.1046;29751 R003.1064;29817 R003.1047;29753 \
    R003.1073;29819 R003.1048;29856 R003.1065;29902 R003.1049"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05478 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (3037021) 67108864, degreeTerms% "05478 1;05479 -\
    1;24476 -1;24558 -1;24864 -1;24925 -1;24867 -1;24930 -1;27300 -1;27334 -1;27461 -1;27545 -1;27\
    773 -1;27858 -1;28475 -1;28530 -1;29134 -1;29200 -1;27456 -1;27554 -1;28477 -1;28532 -1;27780 \
    -1;27867 -1;29136 -1;29202 -1;29675 -1;29697 -1;29751 -1;29817 -1;29753 -1;29819 -1;29856 -1;2\
    9902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05479 P003.1112;24476 R003.1080;24558 R003.1034;24864 R003.1099;24925 R003.1035;24867 R003.107\
    0;24930 R003.1036;27300 R003.1086;27334 R003.1037;27461 R003.1076;27545 R003.1038;27773 R003.1\
    100;27858 R003.1039;28475 R003.1071;28530 R003.1040;29134 R003.1061;29200 R003.1041;27456 R003\
    .1091;27554 R003.1042;28477 R003.1062;28532 R003.1043;27780 R003.1089;27867 R003.1044;29136 R0\
    03.1063;29202 R003.1045;29675 R003.1077;29697 R003.1046;29751 R003.1064;29817 R003.1047;29753 \
    R003.1073;29819 R003.1048;29856 R003.1065;29902 R003.1049"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02540 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2997781) 67108864, degreeTerms% "02540 1;02541 \
    -1;05489 -1;07621 -2;10410 -1;09565 -2;10337 -2;12777 -2;13597 -2;12804 -1;13541 -2;14645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02541 P003.1128;05489 P003.1153;09565 P003.1120;09565 P003.1133;12804 R003.1103;07621 P003.113\
    9;10337 P003.1122;12777 P003.1134;13541 P003.1150;07621 P003.1146;12777 P003.1124;10337 P003.1\
    135;13541 P003.1125;10410 P003.1147;13597 P003.1126;13597 P003.1136;14645 P003.1127"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02540 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (896683) 33554432, degreeTerms% "02540 1;0254\
    3 -1;05439 -1;07621 -1;09551 -1;10410 -1;07585 -1;10337 -1;12767 -2;13597 -2;09529 -1;1277\
    7 -1;10320 -1;13541 -1;13534 -1;14645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02543 P003.1148;05439 P003.1137;07585 P003.1149;09529 P003.1130;10320 P003.1115;09551 P003.115\
    1;12767 P003.1118;12767 P003.1152;13534 P003.1119;07621 P003.1139;10337 P003.1122;12777 P003.1\
    134;13541 P003.1150;10410 P003.1147;13597 P003.1126;13597 P003.1136;14645 P003.1127"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02540 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (896683) 33554432, degreeTerms% "02540 1;0254\
    3 -1;05439 -1;07621 -1;09551 -1;10410 -1;09529 -1;12777 -1;12767 -2;13597 -2;07585 -1;1033\
    7 -1;10320 -1;13541 -1;13534 -1;14645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02543 P003.1148;05439 P003.1137;07585 P003.1149;09529 P003.1130;10320 P003.1115;09551 P003.115\
    1;12767 P003.1118;12767 P003.1152;13534 P003.1119;07621 P003.1139;10337 P003.1122;12777 P003.1\
    134;13541 P003.1150;10410 P003.1147;13597 P003.1126;13597 P003.1136;14645 P003.1127"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02540 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-9083511) 67108864, degreeTerms% "02540 1;0\
    2547 -1;05430 -1;09565 -1;07585 -1;10337 -1;09529 -1;12777 -1;12767 -1;13597 -1;07578 -1;1\
    2804 -1;10320 -2;13541 -2;13534 -1;14645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02547 P003.1148;05430 P003.1112;07578 R003.1104;07585 P003.1149;10320 P003.1115;09529 P003.111\
    6;10320 P003.1117;12767 P003.1118;13534 P003.1119;09565 P003.1120;12804 R003.1103;10337 P003.1\
    122;13541 P003.1150;12777 P003.1124;13541 P003.1125;13597 P003.1126;14645 P003.1127"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02540 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-9083511) 67108864, degreeTerms% "02540 1;0\
    2547 -1;05430 -1;09565 -1;09529 -1;12777 -1;07585 -1;10337 -1;12767 -1;13597 -1;07578 -1;1\
    2804 -1;10320 -2;13541 -2;13534 -1;14645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02547 P003.1148;05430 P003.1112;07578 R003.1104;07585 P003.1149;10320 P003.1115;09529 P003.111\
    6;10320 P003.1117;12767 P003.1118;13534 P003.1119;09565 P003.1120;12804 R003.1103;10337 P003.1\
    122;13541 P003.1150;12777 P003.1124;13541 P003.1125;13597 P003.1126;14645 P003.1127"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05485 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (886777) 16777216, degreeTerms% "05485 1;05489 -\
    1;16346 -1;17133 -2;18735 -1;18245 -2;19139 -2;22351 -2;23003 -2;25692 -1;26209 -2;27051 -1;24\
    559 -1;24927 -2;27335 -1;27548 -2;27861 -2;28531 -2;29201 -2;29698 -1;29818 -2;29903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05489 P003.1112;16346 R003.1018;17133 R003.1019;17133 R003.1020;18735 R003.1021;18245 R003.102\
    2;19139 R003.1023;22351 R003.1024;23003 R003.1025;18245 R003.1026;22351 R003.1027;19139 R003.1\
    028;23003 R003.1029;25692 R003.1030;26209 R003.1031;26209 R003.1032;27051 R003.1033;24559 R003\
    .1034;24927 R003.1035;24927 R003.1036;27335 R003.1037;27548 R003.1038;27861 R003.1039;28531 R0\
    03.1040;29201 R003.1041;27548 R003.1042;28531 R003.1043;27861 R003.1044;29201 R003.1045;29698 \
    R003.1046;29818 R003.1047;29818 R003.1048;29903 R003.1049"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05485 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-53533) 16777216, degreeTerms% "05485 1;05488 -\
    1;16907 -1;17133 -1;18632 -1;18735 -1;18983 -1;19139 -1;22911 -2;23003 -2;22172 -1;22351 -1;26\
    099 -1;26209 -1;27013 -1;27051 -1;24866 -1;24927 -1;27301 -1;27335 -1;27776 -1;27861 -1;29135 \
    -2;29201 -2;28476 -1;28531 -1;29752 -1;29818 -1;29857 -1;29903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05488 R003.1081;16907 R003.1093;17133 R003.1019;18632 R003.1051;18735 R003.1021;18983 R003.105\
    2;19139 R003.1023;22911 R003.1053;23003 R003.1025;22172 R003.1054;22351 R003.1027;22911 R003.1\
    055;23003 R003.1029;26099 R003.1056;26209 R003.1031;27013 R003.1057;27051 R003.1033;24866 R003\
    .1105;24927 R003.1035;27301 R003.1086;27335 R003.1037;27776 R003.1100;27861 R003.1039;29135 R0\
    03.1061;29201 R003.1041;28476 R003.1062;28531 R003.1043;29135 R003.1063;29201 R003.1045;29752 \
    R003.1064;29818 R003.1047;29857 R003.1065;29903 R003.1049"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05485 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-53533) 16777216, degreeTerms% "05485 1;05488 -\
    1;16907 -1;17133 -1;18632 -1;18735 -1;22172 -1;22351 -1;22911 -2;23003 -2;18983 -1;19139 -1;26\
    099 -1;26209 -1;27013 -1;27051 -1;24866 -1;24927 -1;27301 -1;27335 -1;28476 -1;28531 -1;29135 \
    -2;29201 -2;27776 -1;27861 -1;29752 -1;29818 -1;29857 -1;29903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05488 R003.1081;16907 R003.1093;17133 R003.1019;18632 R003.1051;18735 R003.1021;18983 R003.105\
    2;19139 R003.1023;22911 R003.1053;23003 R003.1025;22172 R003.1054;22351 R003.1027;22911 R003.1\
    055;23003 R003.1029;26099 R003.1056;26209 R003.1031;27013 R003.1057;27051 R003.1033;24866 R003\
    .1105;24927 R003.1035;27301 R003.1086;27335 R003.1037;27776 R003.1100;27861 R003.1039;29135 R0\
    03.1061;29201 R003.1041;28476 R003.1062;28531 R003.1043;29135 R003.1063;29201 R003.1045;29752 \
    R003.1064;29818 R003.1047;29857 R003.1065;29903 R003.1049"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05485 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-4265753) 16777216, degreeTerms% "05485 1;0\
    5487 -1;17983 -1;18245 -1;18983 -1;19139 -1;22172 -1;22351 -1;22911 -1;23003 -1;24637 -1;2\
    5692 -1;26099 -2;26209 -2;27013 -1;27051 -1;27457 -1;27548 -1;27776 -1;27861 -1;28476 -1;2\
    8531 -1;29135 -1;29201 -1;29676 -1;29698 -1;29752 -2;29818 -2;29857 -1;29903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05487 R003.1081;17983 R003.1090;18245 R003.1022;18983 R003.1052;19139 R003.1023;22172 R003.106\
    7;22351 R003.1024;22911 R003.1053;23003 R003.1025;24637 R003.1075;25692 R003.1030;26099 R003.1\
    056;26209 R003.1031;26099 R003.1069;26209 R003.1032;27013 R003.1057;27051 R003.1033;27457 R003\
    .1076;27548 R003.1038;27776 R003.1100;27861 R003.1039;28476 R003.1071;28531 R003.1040;29135 R0\
    03.1061;29201 R003.1041;29676 R003.1077;29698 R003.1046;29752 R003.1064;29818 R003.1047;29752 \
    R003.1073;29818 R003.1048;29857 R003.1065;29903 R003.1049"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05776
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05792


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05485 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4265753) 16777216, degreeTerms% "05485 1;05487 \
    -1;17983 -1;18245 -1;22172 -1;22351 -1;18983 -1;19139 -1;22911 -1;23003 -1;24637 -1;25692 -1;2\
    6099 -2;26209 -2;27013 -1;27051 -1;27457 -1;27548 -1;28476 -1;28531 -1;27776 -1;27861 -1;2913\
    5 -1;29201 -1;29676 -1;29698 -1;29752 -2;29818 -2;29857 -1;29903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05487 R003.1081;17983 R003.1090;18245 R003.1022;18983 R003.1052;19139 R003.1023;22172 R003.106\
    7;22351 R003.1024;22911 R003.1053;23003 R003.1025;24637 R003.1075;25692 R003.1030;26099 R003.1\
    056;26209 R003.1031;26099 R003.1069;26209 R003.1032;27013 R003.1057;27051 R003.1033;27457 R003\
    .1076;27548 R003.1038;27776 R003.1100;27861 R003.1039;28476 R003.1071;28531 R003.1040;29135 R0\
    03.1061;29201 R003.1041;29676 R003.1077;29698 R003.1046;29752 R003.1064;29818 R003.1047;29752 \
    R003.1073;29818 R003.1048;29857 R003.1065;29903 R003.1049"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05485 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-7953615) 33554432, degreeTerms% "05485 1;05486 \
    -1;24477 -1;24559 -1;24866 -2;24927 -2;27301 -1;27335 -1;27457 -2;27548 -2;27776 -2;27861 -2;2\
    8476 -2;28531 -2;29135 -2;29201 -2;29676 -1;29698 -1;29752 -2;29818 -2;29857 -1;29903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05486 P003.1112;24477 R003.1080;24559 R003.1034;24866 R003.1105;24927 R003.1035;24866 R003.110\
    6;24927 R003.1036;27301 R003.1086;27335 R003.1037;27457 R003.1076;27548 R003.1038;27776 R003.1\
    100;27861 R003.1039;28476 R003.1071;28531 R003.1040;29135 R003.1061;29201 R003.1041;27457 R003\
    .1091;27548 R003.1042;28476 R003.1062;28531 R003.1043;27776 R003.1089;27861 R003.1044;29135 R0\
    03.1063;29201 R003.1045;29676 R003.1077;29698 R003.1046;29752 R003.1064;29818 R003.1047;29752 \
    R003.1073;29818 R003.1048;29857 R003.1065;29903 R003.1049"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02559 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2300335) 67108864, degreeTerms% "02559 1;02563 \
    -1;05496 -1;07630 -1;07716 -1;10417 -1;09618 -1;10416 -1;12835 -1;13627 -1;09861 -1;13033 -1;1\
    1121 -1;13832 -1;13462 -1;13830 -1;14726 -1;15048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02563 P000.0000;05496 P000.0029;07630 P000.0026;09618 P000.0030;10416 P000.0028;07716 P000.000\
    3;10417 P000.0004;12835 P000.0007;13627 P000.0008;09861 P000.0019;13033 P000.0020;13462 P000.0\
    023;13830 P000.0024;11121 P000.0011;13832 P000.0012;14726 P000.0015;15048 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02559 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1868533) 67108864, degreeTerms% "02559 1;02564 \
    -1;05495 -1;07630 -1;09617 -1;10417 -1;07714 -1;10416 -1;12834 -1;13627 -1;09858 -1;13033 -1;1\
    3464 -1;13832 -1;11118 -1;13830 -1;14723 -1;15048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02564 P000.0000;05495 P000.0025;07630 P000.0026;07714 P000.0027;10416 P000.0028;09617 P003.115\
    4;10417 P000.0004;12834 P000.0006;13627 P000.0008;09858 P000.0018;13033 P000.0020;11118 P000.0\
    022;13830 P000.0024;13464 P000.0045;13832 P000.0012;14723 P000.0014;15048 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02559 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (27997) 33554432, degreeTerms% "02559 1;02561 -1;\
    06338 -1;07716 -1;09617 -1;10417 -1;12520 -1;12835 -1;12834 -1;13627 -1;10378 -1;11121 -1;1346\
    4 -1;13832 -1;14652 -1;14726 -1;14723 -1;15048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02561 P000.0000;06338 P000.0001;09617 P003.1154;07716 P000.0003;10417 P000.0004;12520 P000.000\
    5;12834 P000.0006;12835 P000.0007;13627 P000.0008;10378 P000.0009;13464 P000.0045;11121 P000.0\
    011;13832 P000.0012;14652 P003.1155;14723 P000.0014;14726 P000.0015;15048 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02559 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2628139) 67108864, degreeTerms% "02559 1;02562 \
    -1;06337 -1;09618 -1;07714 -1;10416 -1;12520 -1;12835 -1;12834 -1;13627 -1;10376 -1;13462 -1;1\
    1118 -1;13830 -1;14652 -1;14726 -1;14723 -1;15048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02562 P000.0000;06337 P000.0032;07714 P000.0027;09618 P000.0030;10416 P000.0028;12520 P000.000\
    5;12834 P000.0006;12835 P000.0007;13627 P000.0008;10376 P000.0021;11118 P000.0022;13462 P000.0\
    023;13830 P000.0024;14652 P003.1155;14723 P000.0014;14726 P000.0015;15048 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02559 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-235047) 33554432, degreeTerms% "02559 1;02560 -\
    1;08299 -1;09861 -1;09858 -1;13033 -1;10378 -1;11121 -1;13464 -1;13832 -1;10376 -1;13462 -1;11\
    118 -1;13830 -1;14652 -1;14726 -1;14723 -1;15048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02560 P000.0000;08299 P000.0017;09858 P000.0018;09861 P000.0019;13033 P000.0020;10376 P000.002\
    1;11118 P000.0022;13462 P000.0023;13830 P000.0024;10378 P000.0009;13464 P000.0045;11121 P000.0\
    011;13832 P000.0012;14652 P003.1155;14723 P000.0014;14726 P000.0015;15048 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05490 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1689259) 67108864, degreeTerms% "05490 1;05496 -\
    1;16347 -1;17135 -1;17166 -1;18736 -1;18252 -1;19143 -1;22357 -1;23010 -1;18307 -1;22396 -1;19\
    266 -1;23076 -1;25695 -1;26216 -1;26327 -1;27130 -1;24562 -1;24931 -1;24986 -1;27336 -1;27555 \
    -1;27868 -1;28599 -1;29281 -1;27645 -1;28720 -1;27976 -1;29425 -1;29765 -1;29950 -1;30031 -1;3\
    0208 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05496 P000.0025;16347 P000.0301;17135 P000.0302;17166 P000.0303;18736 P000.0304;18252 R003.110\
    7;19143 P000.0306;22357 P000.0307;23010 P000.0308;18307 P000.0309;22396 P000.0310;19266 P000.0\
    311;23076 P000.0312;25695 P000.0313;26216 P000.0314;26327 P000.0315;27130 P000.0316;24562 P000\
    .0317;24931 P000.0318;24986 P000.0319;27336 P001.0320;27555 P001.0321;27868 P001.0322;28599 P0\
    01.0323;29281 P001.0324;27645 P001.0325;28720 P001.0326;27976 P001.0327;29425 P001.0328;29765 \
    P001.0329;29950 P001.0330;30031 P001.0331;30208 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05490 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (496643) 67108864, degreeTerms% "05490 1;0549\
    5 -1;16912 -1;17135 -1;18633 -1;18736 -1;18986 -1;19143 -1;22916 -1;23010 -1;22226 -1;2239\
    6 -1;22955 -1;23076 -1;26106 -1;26216 -1;27052 -1;27130 -1;24869 -1;24931 -1;27302 -1;2733\
    6 -1;27782 -1;27868 -1;29203 -1;29281 -1;28654 -1;28720 -1;29347 -1;29425 -1;29904 -1;2995\
    0 -1;30117 -1;30208 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05495 P000.0025;16912 P001.0365;17135 P000.0302;18633 P001.0334;18736 P000.0304;18986 P001.033\
    5;19143 P000.0306;22916 P001.0336;23010 P000.0308;22226 P001.0337;22396 P000.0310;22955 P001.0\
    338;23076 P000.0312;26106 P001.0339;26216 P000.0314;27052 P001.0340;27130 P000.0316;24869 P001\
    .0366;24931 P000.0318;27302 P001.0342;27336 P001.0320;27782 R003.1108;27868 P001.0322;29203 P0\
    01.0344;29281 P001.0324;28654 P001.0345;28720 P001.0326;29347 P001.0346;29425 P001.0328;29904 \
    P001.0347;29950 P001.0330;30117 P001.0348;30208 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05490 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-143983) 33554432, degreeTerms% "05490 1;05494 -\
    1;16933 -1;17166 -1;18633 -1;18736 -1;22181 -1;22357 -1;22916 -1;23010 -1;19107 -1;19266 -1;22\
    955 -1;23076 -1;26282 -1;26327 -1;27052 -1;27130 -1;24886 -1;24986 -1;27302 -1;27336 -1;28533 \
    -1;28599 -1;29203 -1;29281 -1;27934 -1;27976 -1;29347 -1;29425 -1;29988 -1;30031 -1;30117 -1;3\
    0208 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05494 P000.0025;16933 P001.0349;17166 P000.0303;18633 P001.0334;18736 P000.0304;22181 P001.035\
    0;22357 P000.0307;22916 P001.0336;23010 P000.0308;19107 P001.0351;19266 P000.0311;22955 P001.0\
    338;23076 P000.0312;26282 R003.1109;26327 P000.0315;27052 P001.0340;27130 P000.0316;24886 P001\
    .0353;24986 P000.0319;27302 P001.0342;27336 P001.0320;28533 P001.0354;28599 P001.0323;29203 P0\
    01.0344;29281 P001.0324;27934 R003.1110;27976 P001.0327;29347 P001.0346;29425 P001.0328;29988 \
    P001.0356;30031 P001.0331;30117 P001.0348;30208 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05490 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1504549) 67108864, degreeTerms% "05490 1;0\
    5493 -1;18027 -1;18252 -1;18986 -1;19143 -1;22181 -1;22357 -1;22916 -1;23010 -1;25647 -1;2\
    5695 -1;26106 -1;26216 -1;26282 -1;26327 -1;27052 -1;27130 -1;27465 -1;27555 -1;27782 -1;2\
    7868 -1;28533 -1;28599 -1;29203 -1;29281 -1;29699 -1;29765 -1;29904 -1;29950 -1;29988 -1;3\
    0031 -1;30117 -1;30208 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05493 P000.0025;18027 P001.0357;18252 R003.1107;18986 P001.0335;19143 P000.0306;22181 P001.035\
    0;22357 P000.0307;22916 P001.0336;23010 P000.0308;25647 R003.1111;25695 P000.0313;26106 P001.0\
    339;26216 P000.0314;26282 R003.1109;26327 P000.0315;27052 P001.0340;27130 P000.0316;27465 P001\
    .0359;27555 P001.0321;27782 R003.1108;27868 P001.0322;28533 P001.0354;28599 P001.0323;29203 P0\
    01.0344;29281 P001.0324;29699 P001.0360;29765 P001.0329;29904 P001.0347;29950 P001.0330;29988 \
    P001.0356;30031 P001.0331;30117 P001.0348;30208 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05490 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (681175) 67108864, degreeTerms% "05490 1;05492 -\
    1;18091 -1;18307 -1;22226 -1;22396 -1;19107 -1;19266 -1;22955 -1;23076 -1;25647 -1;25695 -1;26\
    106 -1;26216 -1;26282 -1;26327 -1;27052 -1;27130 -1;27610 -1;27645 -1;28654 -1;28720 -1;27934 \
    -1;27976 -1;29347 -1;29425 -1;29699 -1;29765 -1;29904 -1;29950 -1;29988 -1;30031 -1;30117 -1;3\
    0208 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05492 P000.0025;18091 P001.0361;18307 P000.0309;22226 P001.0337;22396 P000.0310;19107 P001.035\
    1;19266 P000.0311;22955 P001.0338;23076 P000.0312;25647 R003.1111;25695 P000.0313;26106 P001.0\
    339;26216 P000.0314;26282 R003.1109;26327 P000.0315;27052 P001.0340;27130 P000.0316;27610 R003\
    .1112;27645 P001.0325;28654 P001.0345;28720 P001.0326;27934 R003.1110;27976 P001.0327;29347 P0\
    01.0346;29425 P001.0328;29699 P001.0360;29765 P001.0329;29904 P001.0347;29950 P001.0330;29988 \
    P001.0356;30031 P001.0331;30117 P001.0348;30208 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05490 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-70941) 16777216, degreeTerms% "05490 1;05491 -\
    1;24480 -1;24562 -1;24869 -1;24931 -1;24886 -1;24986 -1;27302 -1;27336 -1;27465 -1;27555 -1;27\
    782 -1;27868 -1;28533 -1;28599 -1;29203 -1;29281 -1;27610 -1;27645 -1;28654 -1;28720 -1;27934 \
    -1;27976 -1;29347 -1;29425 -1;29699 -1;29765 -1;29904 -1;29950 -1;29988 -1;30031 -1;30117 -1;3\
    0208 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05491 P000.0025;24480 P001.0363;24562 P000.0317;24869 P001.0366;24931 P000.0318;24886 P001.035\
    3;24986 P000.0319;27302 P001.0342;27336 P001.0320;27465 P001.0359;27555 P001.0321;27782 R003.1\
    108;27868 P001.0322;28533 P001.0354;28599 P001.0323;29203 P001.0344;29281 P001.0324;27610 R003\
    .1112;27645 P001.0325;28654 P001.0345;28720 P001.0326;27934 R003.1110;27976 P001.0327;29347 P0\
    01.0346;29425 P001.0328;29699 P001.0360;29765 P001.0329;29904 P001.0347;29950 P001.0330;29988 \
    P001.0356;30031 P001.0331;30117 P001.0348;30208 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02580 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-426811) 16777216, degreeTerms% "02580 1;02585 \
    -1;05503 -1;07636 -1;07729 -1;10431 -1;09623 -1;10444 -1;12842 -1;13641 -1;09868 -1;13046 -1;1\
    1134 -1;13852 -1;13482 -1;13857 -1;14740 -1;15055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02585 P000.0000;05503 P000.0025;07636 P000.0026;07729 P000.0027;10431 P000.0028;09623 P003.115\
    4;10444 P000.0004;12842 P000.0006;13641 P000.0008;09868 P000.0018;13046 P000.0020;11134 P000.0\
    022;13852 P000.0024;13482 P000.0045;13857 P000.0012;14740 P000.0014;15055 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02580 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (2625) 16777216, degreeTerms% "02580 1;02584 -1;\
    05523 -1;07636 -1;09643 -1;10431 -1;07733 -1;10444 -1;12853 -1;13641 -1;09893 -1;13046 -1;1347\
    8 -1;13852 -1;11138 -1;13857 -1;14762 -1;15055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02584 P000.0000;05523 P000.0029;07636 P000.0026;09643 P000.0030;10431 P000.0028;07733 P000.000\
    3;10444 P000.0004;12853 P000.0007;13641 P000.0008;09893 P000.0019;13046 P000.0020;13478 P000.0\
    023;13852 P000.0024;11138 P000.0011;13857 P000.0012;14762 P000.0015;15055 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02580 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-966145) 33554432, degreeTerms% "02580 1;02583 \
    -1;06352 -1;07729 -1;09643 -1;10431 -1;12527 -1;12842 -1;12853 -1;13641 -1;10385 -1;11134 -1;1\
    3478 -1;13852 -1;14665 -1;14740 -1;14762 -1;15055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02583 P000.0000;06352 P000.0032;07729 P000.0027;09643 P000.0030;10431 P000.0028;12527 P000.000\
    5;12842 P000.0006;12853 P000.0007;13641 P000.0008;10385 P000.0021;11134 P000.0022;13478 P000.0\
    023;13852 P000.0024;14665 P003.1155;14740 P000.0014;14762 P000.0015;15055 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05808


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02580 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3028647) 67108864, degreeTerms% "02580 1;02582 \
    -1;06232 -1;09623 -1;07733 -1;10444 -1;12527 -1;12842 -1;12853 -1;13641 -1;10296 -1;13482 -1;1\
    1138 -1;13857 -1;14665 -1;14740 -1;14762 -1;15055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02582 P000.0000;06232 P000.0001;09623 P003.1154;07733 P000.0003;10444 P000.0004;12527 P000.000\
    5;12842 P000.0006;12853 P000.0007;13641 P000.0008;10296 P000.0009;13482 P000.0045;11138 P000.0\
    011;13857 P000.0012;14665 P003.1155;14740 P000.0014;14762 P000.0015;15055 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02580 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2404845) 67108864, degreeTerms% "02580 1;02581 \
    -1;08306 -1;09868 -1;09893 -1;13046 -1;10385 -1;11134 -1;13478 -1;13852 -1;10296 -1;13482 -1;1\
    1138 -1;13857 -1;14665 -1;14740 -1;14762 -1;15055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02581 P000.0000;08306 P000.0017;09868 P000.0018;09893 P000.0019;13046 P000.0020;10385 P000.002\
    1;11134 P000.0022;13478 P000.0023;13852 P000.0024;10296 P000.0009;13482 P000.0045;11138 P000.0\
    011;13857 P000.0012;14665 P003.1155;14740 P000.0014;14762 P000.0015;15055 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05497 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-891027) 67108864, degreeTerms% "05497 1;05503 -\
    1;16348 -1;17136 -1;17168 -1;18738 -1;18253 -1;19144 -1;22358 -1;23012 -1;18308 -1;22398 -1;19\
    268 -1;23079 -1;25696 -1;26218 -1;26329 -1;27131 -1;24564 -1;24933 -1;24990 -1;27338 -1;27557 \
    -1;27870 -1;28600 -1;29282 -1;27647 -1;28722 -1;27978 -1;29427 -1;29766 -1;29951 -1;30033 -1;3\
    0209 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05503 P000.0025;16348 P000.0301;17136 P000.0302;17168 P000.0303;18738 P000.0304;18253 R003.110\
    7;19144 P000.0306;22358 P000.0307;23012 P000.0308;18308 P000.0309;22398 P000.0310;19268 P000.0\
    311;23079 P000.0312;25696 P000.0313;26218 P000.0314;26329 P000.0315;27131 P000.0316;24564 P000\
    .0317;24933 P000.0318;24990 P000.0319;27338 P001.0320;27557 P001.0321;27870 P001.0322;28600 P0\
    01.0323;29282 P001.0324;27647 P001.0325;28722 P001.0326;27978 P001.0327;29427 P001.0328;29766 \
    P001.0329;29951 P001.0330;30033 P001.0331;30209 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05497 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (95573) 33554432, degreeTerms% "05497 1;0550\
    2 -1;16913 -1;17136 -1;18634 -1;18738 -1;18987 -1;19144 -1;22917 -1;23012 -1;22228 -1;2239\
    8 -1;22957 -1;23079 -1;26107 -1;26218 -1;27053 -1;27131 -1;24870 -1;24933 -1;27303 -1;2733\
    8 -1;27783 -1;27870 -1;29204 -1;29282 -1;28656 -1;28722 -1;29349 -1;29427 -1;29905 -1;2995\
    1 -1;30118 -1;30209 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05502 P000.0025;16913 P001.0365;17136 P000.0302;18634 P001.0334;18738 P000.0304;18987 P001.033\
    5;19144 P000.0306;22917 P001.0336;23012 P000.0308;22228 P001.0337;22398 P000.0310;22957 P001.0\
    338;23079 P000.0312;26107 P001.0339;26218 P000.0314;27053 P001.0340;27131 P000.0316;24870 R003\
    .1113;24933 P000.0318;27303 R003.1114;27338 P001.0320;27783 R003.1108;27870 P001.0322;29204 P0\
    01.0344;29282 P001.0324;28656 P001.0345;28722 P001.0326;29349 P001.0346;29427 P001.0328;29905 \
    P001.0347;29951 P001.0330;30118 P001.0348;30209 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05497 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1830185) 33554432, degreeTerms% "05497 1;05501 -\
    1;16935 -1;17168 -1;18634 -1;18738 -1;22182 -1;22358 -1;22917 -1;23012 -1;19108 -1;19268 -1;22\
    957 -1;23079 -1;26284 -1;26329 -1;27053 -1;27131 -1;24889 -1;24990 -1;27303 -1;27338 -1;28534 \
    -1;28600 -1;29204 -1;29282 -1;27936 -1;27978 -1;29349 -1;29427 -1;29990 -1;30033 -1;30118 -1;3\
    0209 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05501 P000.0025;16935 P001.0349;17168 P000.0303;18634 P001.0334;18738 P000.0304;22182 P001.035\
    0;22358 P000.0307;22917 P001.0336;23012 P000.0308;19108 P001.0351;19268 P000.0311;22957 P001.0\
    338;23079 P000.0312;26284 R003.1109;26329 P000.0315;27053 P001.0340;27131 P000.0316;24889 P001\
    .0353;24990 P000.0319;27303 R003.1114;27338 P001.0320;28534 P001.0354;28600 P001.0323;29204 P0\
    01.0344;29282 P001.0324;27936 R003.1110;27978 P001.0327;29349 P001.0346;29427 P001.0328;29990 \
    P001.0356;30033 P001.0331;30118 P001.0348;30209 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05497 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2447505) 67108864, degreeTerms% "05497 1;05\
    500 -1;18020 -1;18253 -1;18987 -1;19144 -1;22182 -1;22358 -1;22917 -1;23012 -1;25642 -1;25\
    696 -1;26107 -1;26218 -1;26284 -1;26329 -1;27053 -1;27131 -1;27466 -1;27557 -1;27783 -1;27\
    870 -1;28534 -1;28600 -1;29204 -1;29282 -1;29700 -1;29766 -1;29905 -1;29951 -1;29990 -1;30\
    033 -1;30118 -1;30209 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05500 P000.0025;18020 P001.0357;18253 R003.1107;18987 P001.0335;19144 P000.0306;22182 P001.035\
    0;22358 P000.0307;22917 P001.0336;23012 P000.0308;25642 R003.1111;25696 P000.0313;26107 P001.0\
    339;26218 P000.0314;26284 R003.1109;26329 P000.0315;27053 P001.0340;27131 P000.0316;27466 P001\
    .0359;27557 P001.0321;27783 R003.1108;27870 P001.0322;28534 P001.0354;28600 P001.0323;29204 P0\
    01.0344;29282 P001.0324;29700 P001.0360;29766 P001.0329;29905 P001.0347;29951 P001.0330;29990 \
    P001.0356;30033 P001.0331;30118 P001.0348;30209 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05497 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (52899) 67108864, degreeTerms% "05497 1;0549\
    9 -1;18092 -1;18308 -1;22228 -1;22398 -1;19108 -1;19268 -1;22957 -1;23079 -1;25642 -1;2569\
    6 -1;26107 -1;26218 -1;26284 -1;26329 -1;27053 -1;27131 -1;27612 -1;27647 -1;28656 -1;2872\
    2 -1;27936 -1;27978 -1;29349 -1;29427 -1;29700 -1;29766 -1;29905 -1;29951 -1;29990 -1;3003\
    3 -1;30118 -1;30209 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05499 P000.0025;18092 P001.0361;18308 P000.0309;22228 P001.0337;22398 P000.0310;19108 P001.035\
    1;19268 P000.0311;22957 P001.0338;23079 P000.0312;25642 R003.1111;25696 P000.0313;26107 P001.0\
    339;26218 P000.0314;26284 R003.1109;26329 P000.0315;27053 P001.0340;27131 P000.0316;27612 R003\
    .1112;27647 P001.0325;28656 P001.0345;28722 P001.0326;27936 R003.1110;27978 P001.0327;29349 P0\
    01.0346;29427 P001.0328;29700 P001.0360;29766 P001.0329;29905 P001.0347;29951 P001.0330;29990 \
    P001.0356;30033 P001.0331;30118 P001.0348;30209 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05497 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (3169) 67108864, degreeTerms% "05497 1;05498 \
    -1;24482 -1;24564 -1;24870 -1;24933 -1;24889 -1;24990 -1;27303 -1;27338 -1;27466 -1;27557 \
    -1;27783 -1;27870 -1;28534 -1;28600 -1;29204 -1;29282 -1;27612 -1;27647 -1;28656 -1;28722 \
    -1;27936 -1;27978 -1;29349 -1;29427 -1;29700 -1;29766 -1;29905 -1;29951 -1;29990 -1;30033 \
    -1;30118 -1;30209 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05498 P000.0025;24482 P001.0363;24564 P000.0317;24870 R003.1113;24933 P000.0318;24889 P001.035\
    3;24990 P000.0319;27303 R003.1114;27338 P001.0320;27466 P001.0359;27557 P001.0321;27783 R003.1\
    108;27870 P001.0322;28534 P001.0354;28600 P001.0323;29204 P001.0344;29282 P001.0324;27612 R003\
    .1112;27647 P001.0325;28656 P001.0345;28722 P001.0326;27936 R003.1110;27978 P001.0327;29349 P0\
    01.0346;29427 P001.0328;29700 P001.0360;29766 P001.0329;29905 P001.0347;29951 P001.0330;29990 \
    P001.0356;30033 P001.0331;30118 P001.0348;30209 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02601 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (840867) 67108864, degreeTerms% "02601 1;0260\
    6 -1;05510 -1;07643 -1;07722 -1;10438 -1;09637 -1;10458 -1;12848 -1;13648 -1;09812 -1;1304\
    0 -1;11088 -1;13845 -1;13509 -1;13885 -1;14733 -1;15062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02606 P000.0000;05510 P000.0025;07643 P000.0026;07722 P000.0027;10438 P000.0028;09637 P003.115\
    4;10458 P000.0004;12848 P000.0006;13648 P000.0008;09812 P000.0018;13040 P000.0020;11088 P000.0\
    022;13845 P000.0024;13509 P000.0045;13885 P000.0012;14733 P000.0014;15062 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02601 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-13289) 16777216, degreeTerms% "02601 1;0260\
    5 -1;05530 -1;07643 -1;09650 -1;10438 -1;07746 -1;10458 -1;12859 -1;13648 -1;09879 -1;1304\
    0 -1;13471 -1;13845 -1;11159 -1;13885 -1;14776 -1;15062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02605 P000.0000;05530 P000.0029;07643 P000.0026;09650 P000.0030;10438 P000.0028;07746 P000.000\
    3;10458 P000.0004;12859 P000.0007;13648 P000.0008;09879 P000.0019;13040 P000.0020;13471 P000.0\
    023;13845 P000.0024;11159 P000.0011;13885 P000.0012;14776 P000.0015;15062 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02601 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1159209) 67108864, degreeTerms% "02601 1;0\
    2604 -1;06345 -1;07722 -1;09650 -1;10438 -1;12534 -1;12848 -1;12859 -1;13648 -1;10364 -1;1\
    1088 -1;13471 -1;13845 -1;14658 -1;14733 -1;14776 -1;15062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02604 P000.0000;06345 P000.0032;07722 P000.0027;09650 P000.0030;10438 P000.0028;12534 P000.000\
    5;12848 P000.0006;12859 P000.0007;13648 P000.0008;10364 P000.0021;11088 P000.0022;13471 P000.0\
    023;13845 P000.0024;14658 P000.0033;14733 P000.0014;14776 P000.0015;15062 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02601 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2602081) 67108864, degreeTerms% "02601 1;0\
    2603 -1;06358 -1;09637 -1;07746 -1;10458 -1;12534 -1;12848 -1;12859 -1;13648 -1;10389 -1;1\
    3509 -1;11159 -1;13885 -1;14658 -1;14733 -1;14776 -1;15062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02603 P000.0000;06358 P000.0001;09637 P003.1154;07746 P000.0003;10458 P000.0004;12534 P000.000\
    5;12848 P000.0006;12859 P000.0007;13648 P000.0008;10389 P000.0009;13509 P000.0045;11159 P000.0\
    011;13885 P000.0012;14658 P000.0033;14733 P000.0014;14776 P000.0015;15062 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02601 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2664277) 67108864, degreeTerms% "02601 1;0\
    2602 -1;08251 -1;09812 -1;09879 -1;13040 -1;10364 -1;11088 -1;13471 -1;13845 -1;10389 -1;1\
    3509 -1;11159 -1;13885 -1;14658 -1;14733 -1;14776 -1;15062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02602 P000.0000;08251 P000.0017;09812 P000.0018;09879 P000.0019;13040 P000.0020;10364 P000.002\
    1;11088 P000.0022;13471 P000.0023;13845 P000.0024;10389 P000.0009;13509 P000.0045;11159 P000.0\
    011;13885 P000.0012;14658 P000.0033;14733 P000.0014;14776 P000.0015;15062 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05504 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-181867) 67108864, degreeTerms% "05504 1;05\
    510 -1;16349 -1;17137 -1;17167 -1;18739 -1;18255 -1;19146 -1;22359 -1;23013 -1;18299 -1;22\
    397 -1;19260 -1;23078 -1;25698 -1;26219 -1;26328 -1;27132 -1;24565 -1;24935 -1;24989 -1;27\
    340 -1;27559 -1;27872 -1;28601 -1;29283 -1;27646 -1;28721 -1;27977 -1;29426 -1;29767 -1;29\
    952 -1;30032 -1;30210 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05510 P000.0025;16349 P000.0301;17137 P000.0302;17167 P000.0303;18739 P000.0304;18255 R003.110\
    7;19146 P000.0306;22359 P000.0307;23013 P000.0308;18299 P000.0309;22397 P000.0310;19260 P000.0\
    311;23078 P000.0312;25698 P000.0313;26219 P000.0314;26328 P000.0315;27132 P000.0316;24565 P000\
    .0317;24935 P000.0318;24989 P000.0319;27340 P001.0320;27559 P001.0321;27872 P001.0322;28601 P0\
    01.0323;29283 P001.0324;27646 P001.0325;28721 P001.0326;27977 P001.0327;29426 P001.0328;29767 \
    P001.0329;29952 P001.0330;30032 P001.0331;30210 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05504 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (237233) 33554432, degreeTerms% "05504 1;05509 -\
    1;16914 -1;17137 -1;18635 -1;18739 -1;18988 -1;19146 -1;22918 -1;23013 -1;22227 -1;22397 -1;22\
    956 -1;23078 -1;26108 -1;26219 -1;27054 -1;27132 -1;24871 -1;24935 -1;27304 -1;27340 -1;27785 \
    -1;27872 -1;29205 -1;29283 -1;28655 -1;28721 -1;29348 -1;29426 -1;29906 -1;29952 -1;30119 -1;3\
    0210 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05509 P000.0025;16914 P001.0365;17137 P000.0302;18635 P001.0334;18739 P000.0304;18988 P001.033\
    5;19146 P000.0306;22918 P001.0336;23013 P000.0308;22227 P001.0337;22397 P000.0310;22956 P001.0\
    338;23078 P000.0312;26108 P001.0339;26219 P000.0314;27054 P001.0340;27132 P000.0316;24871 P001\
    .0366;24935 P000.0318;27304 P001.0342;27340 P001.0320;27785 R003.1108;27872 P001.0322;29205 P0\
    01.0344;29283 P001.0324;28655 P001.0345;28721 P001.0326;29348 P001.0346;29426 P001.0328;29906 \
    P001.0347;29952 P001.0330;30119 P001.0348;30210 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05504 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1704211) 67108864, degreeTerms% "05504 1;0\
    5508 -1;16934 -1;17167 -1;18635 -1;18739 -1;22183 -1;22359 -1;22918 -1;23013 -1;19099 -1;1\
    9260 -1;22956 -1;23078 -1;26283 -1;26328 -1;27054 -1;27132 -1;24888 -1;24989 -1;27304 -1;2\
    7340 -1;28535 -1;28601 -1;29205 -1;29283 -1;27935 -1;27977 -1;29348 -1;29426 -1;29989 -1;3\
    0032 -1;30119 -1;30210 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05508 P000.0025;16934 P001.0349;17167 P000.0303;18635 P001.0334;18739 P000.0304;22183 P001.035\
    0;22359 P000.0307;22918 P001.0336;23013 P000.0308;19099 P001.0351;19260 P000.0311;22956 P001.0\
    338;23078 P000.0312;26283 P001.0352;26328 P000.0315;27054 P001.0340;27132 P000.0316;24888 P001\
    .0353;24989 P000.0319;27304 P001.0342;27340 P001.0320;28535 P001.0354;28601 P001.0323;29205 P0\
    01.0344;29283 P001.0324;27935 P001.0355;27977 P001.0327;29348 P001.0346;29426 P001.0328;29989 \
    P001.0356;30032 P001.0331;30119 P001.0348;30210 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05808
end
end

/- ENReplay.Batches.Degree.B0091 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows05824


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05504 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-793121) 16777216, degreeTerms% "05504 1;05507 -\
    1;18028 -1;18255 -1;18988 -1;19146 -1;22183 -1;22359 -1;22918 -1;23013 -1;25648 -1;25698 -1;26\
    108 -1;26219 -1;26283 -1;26328 -1;27054 -1;27132 -1;27468 -1;27559 -1;27785 -1;27872 -1;28535 \
    -1;28601 -1;29205 -1;29283 -1;29701 -1;29767 -1;29906 -1;29952 -1;29989 -1;30032 -1;30119 -1;3\
    0210 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05507 P000.0025;18028 P001.0357;18255 R003.1107;18988 P001.0335;19146 P000.0306;22183 P001.035\
    0;22359 P000.0307;22918 P001.0336;23013 P000.0308;25648 R003.1111;25698 P000.0313;26108 P001.0\
    339;26219 P000.0314;26283 P001.0352;26328 P000.0315;27054 P001.0340;27132 P000.0316;27468 P001\
    .0359;27559 P001.0321;27785 R003.1108;27872 P001.0322;28535 P001.0354;28601 P001.0323;29205 P0\
    01.0344;29283 P001.0324;29701 P001.0360;29767 P001.0329;29906 P001.0347;29952 P001.0330;29989 \
    P001.0356;30032 P001.0331;30119 P001.0348;30210 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05504 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-938755) 33554432, degreeTerms% "05504 1;05506 -\
    1;18084 -1;18299 -1;22227 -1;22397 -1;19099 -1;19260 -1;22956 -1;23078 -1;25648 -1;25698 -1;26\
    108 -1;26219 -1;26283 -1;26328 -1;27054 -1;27132 -1;27611 -1;27646 -1;28655 -1;28721 -1;27935 \
    -1;27977 -1;29348 -1;29426 -1;29701 -1;29767 -1;29906 -1;29952 -1;29989 -1;30032 -1;30119 -1;3\
    0210 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05506 P000.0025;18084 P001.0361;18299 P000.0309;22227 P001.0337;22397 P000.0310;19099 P001.035\
    1;19260 P000.0311;22956 P001.0338;23078 P000.0312;25648 R003.1111;25698 P000.0313;26108 P001.0\
    339;26219 P000.0314;26283 P001.0352;26328 P000.0315;27054 P001.0340;27132 P000.0316;27611 P001\
    .0362;27646 P001.0325;28655 P001.0345;28721 P001.0326;27935 P001.0355;27977 P001.0327;29348 P0\
    01.0346;29426 P001.0328;29701 P001.0360;29767 P001.0329;29906 P001.0347;29952 P001.0330;29989 \
    P001.0356;30032 P001.0331;30119 P001.0348;30210 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05504 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (225959) 8388608, degreeTerms% "05504 1;0550\
    5 -1;24483 -1;24565 -1;24871 -1;24935 -1;24888 -1;24989 -1;27304 -1;27340 -1;27468 -1;2755\
    9 -1;27785 -1;27872 -1;28535 -1;28601 -1;29205 -1;29283 -1;27611 -1;27646 -1;28655 -1;2872\
    1 -1;27935 -1;27977 -1;29348 -1;29426 -1;29701 -1;29767 -1;29906 -1;29952 -1;29989 -1;3003\
    2 -1;30119 -1;30210 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05505 P000.0025;24483 P001.0363;24565 P000.0317;24871 P001.0366;24935 P000.0318;24888 P001.035\
    3;24989 P000.0319;27304 P001.0342;27340 P001.0320;27468 P001.0359;27559 P001.0321;27785 R003.1\
    108;27872 P001.0322;28535 P001.0354;28601 P001.0323;29205 P001.0344;29283 P001.0324;27611 P001\
    .0362;27646 P001.0325;28655 P001.0345;28721 P001.0326;27935 P001.0355;27977 P001.0327;29348 P0\
    01.0346;29426 P001.0328;29701 P001.0360;29767 P001.0329;29906 P001.0347;29952 P001.0330;29989 \
    P001.0356;30032 P001.0331;30119 P001.0348;30210 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05511 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (247981) 16777216, degreeTerms% "05511 1;0551\
    7 -1;16350 -1;17138 -1;17169 -1;18740 -1;18256 -1;19147 -1;22360 -1;23014 -1;18310 -1;2239\
    9 -1;19269 -1;23080 -1;25699 -1;26220 -1;26330 -1;27133 -1;24563 -1;24934 -1;24988 -1;2733\
    9 -1;27558 -1;27871 -1;28602 -1;29284 -1;27648 -1;28723 -1;27979 -1;29428 -1;29768 -1;2995\
    3 -1;30034 -1;30211 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05517 P000.0025;16350 P000.0301;17138 P000.0302;17169 P000.0303;18740 P000.0304;18256 R003.110\
    7;19147 P000.0306;22360 P000.0307;23014 P000.0308;18310 P000.0309;22399 P000.0310;19269 P000.0\
    311;23080 P000.0312;25699 P000.0313;26220 P000.0314;26330 P000.0315;27133 P000.0316;24563 P000\
    .0317;24934 P000.0318;24988 P000.0319;27339 P001.0320;27558 P001.0321;27871 P001.0322;28602 P0\
    01.0323;29284 P001.0324;27648 P001.0325;28723 P001.0326;27979 P001.0327;29428 P001.0328;29768 \
    P001.0329;29953 P001.0330;30034 P001.0331;30211 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05511 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-55185) 16777216, degreeTerms% "05511 1;0551\
    6 -1;16915 -1;17138 -1;18636 -1;18740 -1;18989 -1;19147 -1;22919 -1;23014 -1;22229 -1;2239\
    9 -1;22958 -1;23080 -1;26109 -1;26220 -1;27055 -1;27133 -1;24870 -1;24934 -1;27303 -1;2733\
    9 -1;27784 -1;27871 -1;29206 -1;29284 -1;28657 -1;28723 -1;29350 -1;29428 -1;29907 -1;2995\
    3 -1;30120 -1;30211 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05516 P000.0025;16915 P001.0365;17138 P000.0302;18636 P001.0334;18740 P000.0304;18989 P001.033\
    5;19147 P000.0306;22919 P001.0336;23014 P000.0308;22229 P001.0337;22399 P000.0310;22958 P001.0\
    338;23080 P000.0312;26109 P001.0339;26220 P000.0314;27055 P001.0340;27133 P000.0316;24870 P001\
    .0366;24934 P000.0318;27303 P001.0342;27339 P001.0320;27784 R003.1108;27871 P001.0322;29206 P0\
    01.0344;29284 P001.0324;28657 P001.0345;28723 P001.0326;29350 P001.0346;29428 P001.0328;29907 \
    P001.0347;29953 P001.0330;30120 P001.0348;30211 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05511 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2406459) 67108864, degreeTerms% "05511 1;05\
    515 -1;16936 -1;17169 -1;18636 -1;18740 -1;22184 -1;22360 -1;22919 -1;23014 -1;19109 -1;19\
    269 -1;22958 -1;23080 -1;26285 -1;26330 -1;27055 -1;27133 -1;24887 -1;24988 -1;27303 -1;27\
    339 -1;28536 -1;28602 -1;29206 -1;29284 -1;27937 -1;27979 -1;29350 -1;29428 -1;29991 -1;30\
    034 -1;30120 -1;30211 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05515 P000.0025;16936 P001.0349;17169 P000.0303;18636 P001.0334;18740 P000.0304;22184 P001.035\
    0;22360 P000.0307;22919 P001.0336;23014 P000.0308;19109 P001.0351;19269 P000.0311;22958 P001.0\
    338;23080 P000.0312;26285 R003.1109;26330 P000.0315;27055 P001.0340;27133 P000.0316;24887 P001\
    .0353;24988 P000.0319;27303 P001.0342;27339 P001.0320;28536 P001.0354;28602 P001.0323;29206 P0\
    01.0344;29284 P001.0324;27937 R003.1110;27979 P001.0327;29350 P001.0346;29428 P001.0328;29991 \
    P001.0356;30034 P001.0331;30120 P001.0348;30211 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05511 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (327197) 67108864, degreeTerms% "05511 1;0551\
    4 -1;18029 -1;18256 -1;18989 -1;19147 -1;22184 -1;22360 -1;22919 -1;23014 -1;25649 -1;2569\
    9 -1;26109 -1;26220 -1;26285 -1;26330 -1;27055 -1;27133 -1;27467 -1;27558 -1;27784 -1;2787\
    1 -1;28536 -1;28602 -1;29206 -1;29284 -1;29702 -1;29768 -1;29907 -1;29953 -1;29991 -1;3003\
    4 -1;30120 -1;30211 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05514 P000.0025;18029 P001.0357;18256 R003.1107;18989 P001.0335;19147 P000.0306;22184 P001.035\
    0;22360 P000.0307;22919 P001.0336;23014 P000.0308;25649 R003.1111;25699 P000.0313;26109 P001.0\
    339;26220 P000.0314;26285 R003.1109;26330 P000.0315;27055 P001.0340;27133 P000.0316;27467 P001\
    .0359;27558 P001.0321;27784 R003.1108;27871 P001.0322;28536 P001.0354;28602 P001.0323;29206 P0\
    01.0344;29284 P001.0324;29702 P001.0360;29768 P001.0329;29907 P001.0347;29953 P001.0330;29991 \
    P001.0356;30034 P001.0331;30120 P001.0348;30211 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05511 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-685935) 67108864, degreeTerms% "05511 1;05513 -\
    1;18093 -1;18310 -1;22229 -1;22399 -1;19109 -1;19269 -1;22958 -1;23080 -1;25649 -1;25699 -1;26\
    109 -1;26220 -1;26285 -1;26330 -1;27055 -1;27133 -1;27613 -1;27648 -1;28657 -1;28723 -1;27937 \
    -1;27979 -1;29350 -1;29428 -1;29702 -1;29768 -1;29907 -1;29953 -1;29991 -1;30034 -1;30120 -1;3\
    0211 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05513 P000.0025;18093 P001.0361;18310 P000.0309;22229 P001.0337;22399 P000.0310;19109 P001.035\
    1;19269 P000.0311;22958 P001.0338;23080 P000.0312;25649 R003.1111;25699 P000.0313;26109 P001.0\
    339;26220 P000.0314;26285 R003.1109;26330 P000.0315;27055 P001.0340;27133 P000.0316;27613 R003\
    .1112;27648 P001.0325;28657 P001.0345;28723 P001.0326;27937 R003.1110;27979 P001.0327;29350 P0\
    01.0346;29428 P001.0328;29702 P001.0360;29768 P001.0329;29907 P001.0347;29953 P001.0330;29991 \
    P001.0356;30034 P001.0331;30120 P001.0348;30211 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05511 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2338979) 67108864, degreeTerms% "05511 1;05\
    512 -1;24481 -1;24563 -1;24870 -1;24934 -1;24887 -1;24988 -1;27303 -1;27339 -1;27467 -1;27\
    558 -1;27784 -1;27871 -1;28536 -1;28602 -1;29206 -1;29284 -1;27613 -1;27648 -1;28657 -1;28\
    723 -1;27937 -1;27979 -1;29350 -1;29428 -1;29702 -1;29768 -1;29907 -1;29953 -1;29991 -1;30\
    034 -1;30120 -1;30211 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05512 P000.0025;24481 P001.0363;24563 P000.0317;24870 P001.0366;24934 P000.0318;24887 P001.035\
    3;24988 P000.0319;27303 P001.0342;27339 P001.0320;27467 P001.0359;27558 P001.0321;27784 R003.1\
    108;27871 P001.0322;28536 P001.0354;28602 P001.0323;29206 P001.0344;29284 P001.0324;27613 R003\
    .1112;27648 P001.0325;28657 P001.0345;28723 P001.0326;27937 R003.1110;27979 P001.0327;29350 P0\
    01.0346;29428 P001.0328;29702 P001.0360;29768 P001.0329;29907 P001.0347;29953 P001.0330;29991 \
    P001.0356;30034 P001.0331;30120 P001.0348;30211 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02575 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2141873) 67108864, degreeTerms% "02575 1;02579 \
    -1;05524 -1;07635 -1;07735 -1;10445 -1;09644 -1;10430 -1;12854 -1;13640 -1;09896 -1;13044 -1;1\
    1141 -1;13859 -1;13476 -1;13850 -1;14765 -1;15054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02579 P000.0000;05524 P000.0029;07635 P000.0026;09644 P000.0030;10430 P000.0028;07735 P000.000\
    3;10445 P000.0004;12854 P000.0007;13640 P000.0008;09896 P000.0019;13044 P000.0020;13476 P000.0\
    023;13850 P000.0024;11141 P000.0011;13859 P000.0012;14765 P000.0015;15054 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02575 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-675335) 33554432, degreeTerms% "02575 1;02584 \
    -1;05502 -1;07635 -1;09622 -1;10445 -1;07727 -1;10430 -1;12841 -1;13640 -1;09865 -1;13044 -1;1\
    3483 -1;13859 -1;11131 -1;13850 -1;14737 -1;15054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02584 P000.0000;05502 P000.0025;07635 P000.0026;07727 P000.0027;10430 P000.0028;09622 P000.000\
    2;10445 P000.0004;12841 P000.0006;13640 P000.0008;09865 P000.0018;13044 P000.0020;11131 P000.0\
    022;13850 P000.0024;13483 P000.0010;13859 P000.0012;14737 P000.0014;15054 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02575 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-731839) 33554432, degreeTerms% "02575 1;02577 \
    -1;06233 -1;07735 -1;09622 -1;10445 -1;12526 -1;12854 -1;12841 -1;13640 -1;10298 -1;11141 -1;1\
    3483 -1;13859 -1;14662 -1;14765 -1;14737 -1;15054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02577 P000.0000;06233 P000.0001;09622 P000.0002;07735 P000.0003;10445 P000.0004;12526 P000.000\
    5;12841 P000.0006;12854 P000.0007;13640 P000.0008;10298 P000.0009;13483 P000.0010;11141 P000.0\
    011;13859 P000.0012;14662 P003.1155;14737 P000.0014;14765 P000.0015;15054 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02575 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2042645) 67108864, degreeTerms% "02575 1;0\
    2578 -1;06351 -1;09644 -1;07727 -1;10430 -1;12526 -1;12854 -1;12841 -1;13640 -1;10383 -1;1\
    3476 -1;11131 -1;13850 -1;14662 -1;14765 -1;14737 -1;15054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02578 P000.0000;06351 P000.0032;07727 P000.0027;09644 P000.0030;10430 P000.0028;12526 P000.000\
    5;12841 P000.0006;12854 P000.0007;13640 P000.0008;10383 P000.0021;11131 P000.0022;13476 P000.0\
    023;13850 P000.0024;14662 P003.1155;14737 P000.0014;14765 P000.0015;15054 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02575 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (41753) 8388608, degreeTerms% "02575 1;02576 -1;\
    08304 -1;09896 -1;09865 -1;13044 -1;10298 -1;11141 -1;13483 -1;13859 -1;10383 -1;13476 -1;1113\
    1 -1;13850 -1;14662 -1;14765 -1;14737 -1;15054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02576 P000.0000;08304 P000.0017;09865 P000.0018;09896 P000.0019;13044 P000.0020;10383 P000.002\
    1;11131 P000.0022;13476 P000.0023;13850 P000.0024;10298 P000.0009;13483 P000.0010;11141 P000.0\
    011;13859 P000.0012;14662 P003.1155;14737 P000.0014;14765 P000.0015;15054 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05518 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (241473) 8388608, degreeTerms% "05518 1;0552\
    4 -1;16351 -1;17139 -1;17170 -1;18741 -1;18257 -1;19149 -1;22361 -1;23016 -1;18313 -1;2240\
    0 -1;19270 -1;23081 -1;25701 -1;26222 -1;26334 -1;27138 -1;24566 -1;24937 -1;24991 -1;2734\
    2 -1;27560 -1;27874 -1;28606 -1;29289 -1;27651 -1;28727 -1;27983 -1;29433 -1;29772 -1;2995\
    8 -1;30039 -1;30212 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05524 P000.0025;16351 P000.0301;17139 P000.0302;17170 P000.0303;18741 P000.0304;18257 R003.110\
    7;19149 P000.0306;22361 P000.0307;23016 P000.0308;18313 P000.0309;22400 P000.0310;19270 P000.0\
    311;23081 P000.0312;25701 P000.0313;26222 P000.0314;26334 P000.0315;27138 P000.0316;24566 P000\
    .0317;24937 P000.0318;24991 P000.0319;27342 P001.0320;27560 P001.0321;27874 P001.0322;28606 P0\
    01.0323;29289 P001.0324;27651 P001.0325;28727 P001.0326;27983 P001.0327;29433 P001.0328;29772 \
    P001.0329;29958 P001.0330;30039 P001.0331;30212 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05518 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1760009) 67108864, degreeTerms% "05518 1;05\
    523 -1;16913 -1;17139 -1;18637 -1;18741 -1;18990 -1;19149 -1;22920 -1;23016 -1;22230 -1;22\
    400 -1;22959 -1;23081 -1;26111 -1;26222 -1;27060 -1;27138 -1;24870 -1;24937 -1;27305 -1;27\
    342 -1;27784 -1;27874 -1;29211 -1;29289 -1;28661 -1;28727 -1;29355 -1;29433 -1;29912 -1;29\
    958 -1;30121 -1;30212 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05523 P000.0025;16913 P001.0333;17139 P000.0302;18637 P001.0334;18741 P000.0304;18990 P001.033\
    5;19149 P000.0306;22920 P001.0336;23016 P000.0308;22230 P001.0337;22400 P000.0310;22959 P001.0\
    338;23081 P000.0312;26111 P001.0339;26222 P000.0314;27060 P001.0340;27138 P000.0316;24870 R003\
    .1115;24937 P000.0318;27305 P001.0342;27342 P001.0320;27784 P001.0343;27874 P001.0322;29211 P0\
    01.0344;29289 P001.0324;28661 P001.0345;28727 P001.0326;29355 P001.0346;29433 P001.0328;29912 \
    P001.0347;29958 P001.0330;30121 P001.0348;30212 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05840


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05518 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-434783) 67108864, degreeTerms% "05518 1;05522 -\
    1;16937 -1;17170 -1;18637 -1;18741 -1;22185 -1;22361 -1;22920 -1;23016 -1;19110 -1;19270 -1;22\
    959 -1;23081 -1;26289 -1;26334 -1;27060 -1;27138 -1;24890 -1;24991 -1;27305 -1;27342 -1;28540 \
    -1;28606 -1;29211 -1;29289 -1;27941 -1;27983 -1;29355 -1;29433 -1;29996 -1;30039 -1;30121 -1;3\
    0212 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05522 P000.0025;16937 P001.0349;17170 P000.0303;18637 P001.0334;18741 P000.0304;22185 P001.035\
    0;22361 P000.0307;22920 P001.0336;23016 P000.0308;19110 P001.0351;19270 P000.0311;22959 P001.0\
    338;23081 P000.0312;26289 R003.1109;26334 P000.0315;27060 P001.0340;27138 P000.0316;24890 P001\
    .0353;24991 P000.0319;27305 P001.0342;27342 P001.0320;28540 P001.0354;28606 P001.0323;29211 P0\
    01.0344;29289 P001.0324;27941 R003.1110;27983 P001.0327;29355 P001.0346;29433 P001.0328;29996 \
    P001.0356;30039 P001.0331;30121 P001.0348;30212 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05518 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1900985) 67108864, degreeTerms% "05518 1;05\
    521 -1;18032 -1;18257 -1;18990 -1;19149 -1;22185 -1;22361 -1;22920 -1;23016 -1;25653 -1;25\
    701 -1;26111 -1;26222 -1;26289 -1;26334 -1;27060 -1;27138 -1;27469 -1;27560 -1;27784 -1;27\
    874 -1;28540 -1;28606 -1;29211 -1;29289 -1;29706 -1;29772 -1;29912 -1;29958 -1;29996 -1;30\
    039 -1;30121 -1;30212 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05521 P000.0025;18032 P001.0357;18257 R003.1107;18990 P001.0335;19149 P000.0306;22185 P001.035\
    0;22361 P000.0307;22920 P001.0336;23016 P000.0308;25653 R003.1111;25701 P000.0313;26111 P001.0\
    339;26222 P000.0314;26289 R003.1109;26334 P000.0315;27060 P001.0340;27138 P000.0316;27469 P001\
    .0359;27560 P001.0321;27784 P001.0343;27874 P001.0322;28540 P001.0354;28606 P001.0323;29211 P0\
    01.0344;29289 P001.0324;29706 P001.0360;29772 P001.0329;29912 P001.0347;29958 P001.0330;29996 \
    P001.0356;30039 P001.0331;30121 P001.0348;30212 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05518 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1831281) 33554432, degreeTerms% "05518 1;05\
    520 -1;18096 -1;18313 -1;22230 -1;22400 -1;19110 -1;19270 -1;22959 -1;23081 -1;25653 -1;25\
    701 -1;26111 -1;26222 -1;26289 -1;26334 -1;27060 -1;27138 -1;27616 -1;27651 -1;28661 -1;28\
    727 -1;27941 -1;27983 -1;29355 -1;29433 -1;29706 -1;29772 -1;29912 -1;29958 -1;29996 -1;30\
    039 -1;30121 -1;30212 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05520 P000.0025;18096 P001.0361;18313 P000.0309;22230 P001.0337;22400 P000.0310;19110 P001.035\
    1;19270 P000.0311;22959 P001.0338;23081 P000.0312;25653 R003.1111;25701 P000.0313;26111 P001.0\
    339;26222 P000.0314;26289 R003.1109;26334 P000.0315;27060 P001.0340;27138 P000.0316;27616 R003\
    .1112;27651 P001.0325;28661 P001.0345;28727 P001.0326;27941 R003.1110;27983 P001.0327;29355 P0\
    01.0346;29433 P001.0328;29706 P001.0360;29772 P001.0329;29912 P001.0347;29958 P001.0330;29996 \
    P001.0356;30039 P001.0331;30121 P001.0348;30212 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05518 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-381757) 33554432, degreeTerms% "05518 1;05519 -\
    1;24484 -1;24566 -1;24870 -1;24937 -1;24890 -1;24991 -1;27305 -1;27342 -1;27469 -1;27560 -1;27\
    784 -1;27874 -1;28540 -1;28606 -1;29211 -1;29289 -1;27616 -1;27651 -1;28661 -1;28727 -1;27941 \
    -1;27983 -1;29355 -1;29433 -1;29706 -1;29772 -1;29912 -1;29958 -1;29996 -1;30039 -1;30121 -1;3\
    0212 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05519 P000.0025;24484 P001.0363;24566 P000.0317;24870 R003.1115;24937 P000.0318;24890 P001.035\
    3;24991 P000.0319;27305 P001.0342;27342 P001.0320;27469 P001.0359;27560 P001.0321;27784 P001.0\
    343;27874 P001.0322;28540 P001.0354;28606 P001.0323;29211 P001.0344;29289 P001.0324;27616 R003\
    .1112;27651 P001.0325;28661 P001.0345;28727 P001.0326;27941 R003.1110;27983 P001.0327;29355 P0\
    01.0346;29433 P001.0328;29706 P001.0360;29772 P001.0329;29912 P001.0347;29958 P001.0330;29996 \
    P001.0356;30039 P001.0331;30121 P001.0348;30212 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02596 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (159125) 67108864, degreeTerms% "02596 1;0260\
    0 -1;05531 -1;07642 -1;07748 -1;10459 -1;09651 -1;10437 -1;12860 -1;13647 -1;09882 -1;1303\
    8 -1;11162 -1;13887 -1;13469 -1;13843 -1;14779 -1;15061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02600 P000.0000;05531 P000.0029;07642 P000.0026;09651 P000.0030;10437 P000.0028;07748 P000.000\
    3;10459 P000.0004;12860 P000.0007;13647 P000.0008;09882 P000.0019;13038 P000.0020;13469 P000.0\
    023;13843 P000.0024;11162 P000.0011;13887 P000.0012;14779 P000.0015;15061 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02596 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1435447) 33554432, degreeTerms% "02596 1;02605 -\
    1;05509 -1;07642 -1;09636 -1;10459 -1;07720 -1;10437 -1;12847 -1;13647 -1;09809 -1;13038 -1;13\
    511 -1;13887 -1;11085 -1;13843 -1;14730 -1;15061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02605 P000.0000;05509 P000.0025;07642 P000.0026;07720 P000.0027;10437 P000.0028;09636 P003.115\
    4;10459 P000.0004;12847 P000.0006;13647 P000.0008;09809 P000.0018;13038 P000.0020;11085 P000.0\
    022;13843 P000.0024;13511 P000.0045;13887 P000.0012;14730 P000.0014;15061 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02596 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (274163) 33554432, degreeTerms% "02596 1;0259\
    8 -1;06359 -1;07748 -1;09636 -1;10459 -1;12533 -1;12860 -1;12847 -1;13647 -1;10390 -1;1116\
    2 -1;13511 -1;13887 -1;14656 -1;14779 -1;14730 -1;15061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02598 P000.0000;06359 P000.0001;09636 P003.1154;07748 P000.0003;10459 P000.0004;12533 P000.000\
    5;12847 P000.0006;12860 P000.0007;13647 P000.0008;10390 P000.0034;13511 P000.0045;11162 P000.0\
    011;13887 P000.0012;14656 P000.0033;14730 P000.0014;14779 P000.0015;15061 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02596 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (341165) 67108864, degreeTerms% "02596 1;0259\
    9 -1;06344 -1;09651 -1;07720 -1;10437 -1;12533 -1;12860 -1;12847 -1;13647 -1;10362 -1;1346\
    9 -1;11085 -1;13843 -1;14656 -1;14779 -1;14730 -1;15061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02599 P000.0000;06344 P000.0032;07720 P000.0027;09651 P000.0030;10437 P000.0028;12533 P000.000\
    5;12847 P000.0006;12860 P000.0007;13647 P000.0008;10362 P000.0021;11085 P000.0022;13469 P000.0\
    023;13843 P000.0024;14656 P000.0033;14730 P000.0014;14779 P000.0015;15061 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02596 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (156271) 67108864, degreeTerms% "02596 1;0259\
    7 -1;08249 -1;09882 -1;09809 -1;13038 -1;10390 -1;11162 -1;13511 -1;13887 -1;10362 -1;1346\
    9 -1;11085 -1;13843 -1;14656 -1;14779 -1;14730 -1;15061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02597 P000.0000;08249 P000.0017;09809 P000.0018;09882 P000.0019;13038 P000.0020;10362 P000.002\
    1;11085 P000.0022;13469 P000.0023;13843 P000.0024;10390 P000.0034;13511 P000.0045;11162 P000.0\
    011;13887 P000.0012;14656 P000.0033;14730 P000.0014;14779 P000.0015;15061 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05525 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-585795) 67108864, degreeTerms% "05525 1;05531 -\
    1;16352 -1;17140 -1;17172 -1;18743 -1;18258 -1;19150 -1;22362 -1;23017 -1;18311 -1;22402 -1;19\
    273 -1;23085 -1;25700 -1;26223 -1;26336 -1;27139 -1;24567 -1;24938 -1;24994 -1;27343 -1;27561 \
    -1;27875 -1;28607 -1;29290 -1;27653 -1;28729 -1;27985 -1;29435 -1;29773 -1;29959 -1;30041 -1;3\
    0213 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05531 P000.0025;16352 P000.0301;17140 P000.0302;17172 P000.0303;18743 P000.0304;18258 R003.110\
    7;19150 P000.0306;22362 P000.0307;23017 P000.0308;18311 P000.0309;22402 P000.0310;19273 P000.0\
    311;23085 P000.0312;25700 P000.0313;26223 P000.0314;26336 P000.0315;27139 P000.0316;24567 P000\
    .0317;24938 P000.0318;24994 P000.0319;27343 P001.0320;27561 P001.0321;27875 P001.0322;28607 P0\
    01.0323;29290 P001.0324;27653 P001.0325;28729 P001.0326;27985 P001.0327;29435 P001.0328;29773 \
    P001.0329;29959 P001.0330;30041 P001.0331;30213 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05525 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (258563) 8388608, degreeTerms% "05525 1;0553\
    0 -1;16914 -1;17140 -1;18639 -1;18743 -1;18991 -1;19150 -1;22921 -1;23017 -1;22232 -1;2240\
    2 -1;22963 -1;23085 -1;26112 -1;26223 -1;27061 -1;27139 -1;24871 -1;24938 -1;27306 -1;2734\
    3 -1;27785 -1;27875 -1;29212 -1;29290 -1;28663 -1;28729 -1;29357 -1;29435 -1;29913 -1;2995\
    9 -1;30122 -1;30213 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05530 P000.0025;16914 P001.0333;17140 P000.0302;18639 P001.0334;18743 P000.0304;18991 P001.033\
    5;19150 P000.0306;22921 P001.0336;23017 P000.0308;22232 P001.0337;22402 P000.0310;22963 P001.0\
    338;23085 P000.0312;26112 P001.0339;26223 P000.0314;27061 P001.0340;27139 P000.0316;24871 R003\
    .1115;24938 P000.0318;27306 P001.0342;27343 P001.0320;27785 P001.0343;27875 P001.0322;29212 P0\
    01.0344;29290 P001.0324;28663 P001.0345;28729 P001.0326;29357 P001.0346;29435 P001.0328;29913 \
    P001.0347;29959 P001.0330;30122 P001.0348;30213 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05525 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (220459) 16777216, degreeTerms% "05525 1;05529 -\
    1;16940 -1;17172 -1;18639 -1;18743 -1;22186 -1;22362 -1;22921 -1;23017 -1;19113 -1;19273 -1;22\
    963 -1;23085 -1;26291 -1;26336 -1;27061 -1;27139 -1;24893 -1;24994 -1;27306 -1;27343 -1;28541 \
    -1;28607 -1;29212 -1;29290 -1;27943 -1;27985 -1;29357 -1;29435 -1;29998 -1;30041 -1;30122 -1;3\
    0213 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05529 P000.0025;16940 P001.0349;17172 P000.0303;18639 P001.0334;18743 P000.0304;22186 P001.035\
    0;22362 P000.0307;22921 P001.0336;23017 P000.0308;19113 P001.0351;19273 P000.0311;22963 P001.0\
    338;23085 P000.0312;26291 R003.1109;26336 P000.0315;27061 P001.0340;27139 P000.0316;24893 P001\
    .0353;24994 P000.0319;27306 P001.0342;27343 P001.0320;28541 P001.0354;28607 P001.0323;29212 P0\
    01.0344;29290 P001.0324;27943 R003.1110;27985 P001.0327;29357 P001.0346;29435 P001.0328;29998 \
    P001.0356;30041 P001.0331;30122 P001.0348;30213 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05525 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1477497) 67108864, degreeTerms% "05525 1;0\
    5528 -1;18033 -1;18258 -1;18991 -1;19150 -1;22186 -1;22362 -1;22921 -1;23017 -1;25652 -1;2\
    5700 -1;26112 -1;26223 -1;26291 -1;26336 -1;27061 -1;27139 -1;27470 -1;27561 -1;27785 -1;2\
    7875 -1;28541 -1;28607 -1;29212 -1;29290 -1;29707 -1;29773 -1;29913 -1;29959 -1;29998 -1;3\
    0041 -1;30122 -1;30213 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05528 P000.0025;18033 P001.0357;18258 R003.1107;18991 P001.0335;19150 P000.0306;22186 P001.035\
    0;22362 P000.0307;22921 P001.0336;23017 P000.0308;25652 R003.1111;25700 P000.0313;26112 P001.0\
    339;26223 P000.0314;26291 R003.1109;26336 P000.0315;27061 P001.0340;27139 P000.0316;27470 P001\
    .0359;27561 P001.0321;27785 P001.0343;27875 P001.0322;28541 P001.0354;28607 P001.0323;29212 P0\
    01.0344;29290 P001.0324;29707 P001.0360;29773 P001.0329;29913 P001.0347;29959 P001.0330;29998 \
    P001.0356;30041 P001.0331;30122 P001.0348;30213 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05525 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3651001) 67108864, degreeTerms% "05525 1;0\
    5527 -1;18094 -1;18311 -1;22232 -1;22402 -1;19113 -1;19273 -1;22963 -1;23085 -1;25652 -1;2\
    5700 -1;26112 -1;26223 -1;26291 -1;26336 -1;27061 -1;27139 -1;27618 -1;27653 -1;28663 -1;2\
    8729 -1;27943 -1;27985 -1;29357 -1;29435 -1;29707 -1;29773 -1;29913 -1;29959 -1;29998 -1;3\
    0041 -1;30122 -1;30213 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05527 P000.0025;18094 P001.0361;18311 P000.0309;22232 P001.0337;22402 P000.0310;19113 P001.035\
    1;19273 P000.0311;22963 P001.0338;23085 P000.0312;25652 R003.1111;25700 P000.0313;26112 P001.0\
    339;26223 P000.0314;26291 R003.1109;26336 P000.0315;27061 P001.0340;27139 P000.0316;27618 R003\
    .1112;27653 P001.0325;28663 P001.0345;28729 P001.0326;27943 R003.1110;27985 P001.0327;29357 P0\
    01.0346;29435 P001.0328;29707 P001.0360;29773 P001.0329;29913 P001.0347;29959 P001.0330;29998 \
    P001.0356;30041 P001.0331;30122 P001.0348;30213 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05525 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2035181) 67108864, degreeTerms% "05525 1;0\
    5526 -1;24485 -1;24567 -1;24871 -1;24938 -1;24893 -1;24994 -1;27306 -1;27343 -1;27470 -1;2\
    7561 -1;27785 -1;27875 -1;28541 -1;28607 -1;29212 -1;29290 -1;27618 -1;27653 -1;28663 -1;2\
    8729 -1;27943 -1;27985 -1;29357 -1;29435 -1;29707 -1;29773 -1;29913 -1;29959 -1;29998 -1;3\
    0041 -1;30122 -1;30213 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05526 P000.0025;24485 P001.0363;24567 P000.0317;24871 R003.1115;24938 P000.0318;24893 P001.035\
    3;24994 P000.0319;27306 P001.0342;27343 P001.0320;27470 P001.0359;27561 P001.0321;27785 P001.0\
    343;27875 P001.0322;28541 P001.0354;28607 P001.0323;29212 P001.0344;29290 P001.0324;27618 R003\
    .1112;27653 P001.0325;28663 P001.0345;28729 P001.0326;27943 R003.1110;27985 P001.0327;29357 P0\
    01.0346;29435 P001.0328;29707 P001.0360;29773 P001.0329;29913 P001.0347;29959 P001.0330;29998 \
    P001.0356;30041 P001.0331;30122 P001.0348;30213 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02614 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-987821) 33554432, degreeTerms% "02614 1;02618 \
    -1;05538 -1;07647 -1;07742 -1;10473 -1;09658 -1;10472 -1;12867 -1;13660 -1;09903 -1;13050 -1;1\
    1155 -1;13873 -1;13495 -1;13871 -1;14772 -1;15067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02618 P000.0000;05538 P000.0029;07647 P000.0026;09658 P000.0030;10472 P000.0028;07742 P000.000\
    3;10473 P000.0004;12867 P000.0007;13660 P000.0008;09903 P000.0019;13050 P000.0020;13495 P000.0\
    023;13871 P000.0024;11155 P000.0011;13873 P000.0012;14772 P000.0015;15067 P000.0016"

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

end EN.Certificate.ReplayDegreeRows.Rows05840
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05856


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02614 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-304593) 8388608, degreeTerms% "02614 1;0261\
    9 -1;05537 -1;07647 -1;09657 -1;10473 -1;07740 -1;10472 -1;12866 -1;13660 -1;09900 -1;1305\
    0 -1;13497 -1;13873 -1;11152 -1;13871 -1;14769 -1;15067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02619 P000.0000;05537 P000.0025;07647 P000.0026;07740 P000.0027;10472 P000.0028;09657 P003.115\
    4;10473 P000.0004;12866 P000.0006;13660 P000.0008;09900 P000.0018;13050 P000.0020;11152 P000.0\
    022;13871 P000.0024;13497 P000.0045;13873 P000.0012;14769 P000.0014;15067 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02614 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1078959) 67108864, degreeTerms% "02614 1;02616 \
    -1;06275 -1;07742 -1;09657 -1;10473 -1;12537 -1;12867 -1;12866 -1;13660 -1;10344 -1;11155 -1;1\
    3497 -1;13873 -1;14676 -1;14772 -1;14769 -1;15067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02616 P000.0000;06275 P000.0001;09657 P003.1154;07742 P000.0003;10473 P000.0004;12537 P000.004\
    6;12866 P000.0006;12867 P000.0007;13660 P000.0008;10344 P000.0034;13497 P000.0045;11155 P000.0\
    011;13873 P000.0012;14676 P000.0047;14769 P000.0014;14772 P000.0015;15067 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02614 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1208937) 67108864, degreeTerms% "02614 1;02617 \
    -1;06274 -1;09658 -1;07740 -1;10472 -1;12537 -1;12867 -1;12866 -1;13660 -1;10343 -1;13495 -1;1\
    1152 -1;13871 -1;14676 -1;14772 -1;14769 -1;15067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02617 P000.0000;06274 P000.0032;07740 P000.0027;09658 P000.0030;10472 P000.0028;12537 P000.004\
    6;12866 P000.0006;12867 P000.0007;13660 P000.0008;10343 P000.0040;11152 P000.0022;13495 P000.0\
    023;13871 P000.0024;14676 P000.0047;14769 P000.0014;14772 P000.0015;15067 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02614 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-325419) 33554432, degreeTerms% "02614 1;02615 -\
    1;08311 -1;09903 -1;09900 -1;13050 -1;10344 -1;11155 -1;13497 -1;13873 -1;10343 -1;13495 -1;11\
    152 -1;13871 -1;14676 -1;14772 -1;14769 -1;15067 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02615 P000.0000;08311 P000.0017;09900 P000.0018;09903 P000.0019;13050 P000.0020;10343 P000.004\
    0;11152 P000.0022;13495 P000.0023;13871 P000.0024;10344 P000.0034;13497 P000.0045;11155 P000.0\
    011;13873 P000.0012;14676 P000.0047;14769 P000.0014;14772 P000.0015;15067 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05532 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (55957) 67108864, degreeTerms% "05532 1;0553\
    8 -1;16353 -1;17141 -1;17171 -1;18745 -1;18259 -1;19152 -1;22363 -1;23020 -1;18314 -1;2240\
    1 -1;19272 -1;23083 -1;25703 -1;26226 -1;26335 -1;27140 -1;24568 -1;24940 -1;24993 -1;2734\
    6 -1;27564 -1;27878 -1;28608 -1;29291 -1;27652 -1;28728 -1;27984 -1;29434 -1;29774 -1;2996\
    0 -1;30040 -1;30214 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05538 P000.0025;16353 P000.0301;17141 P000.0302;17171 P000.0303;18745 P000.0304;18259 R003.110\
    7;19152 P000.0306;22363 P000.0307;23020 P000.0308;18314 P000.0309;22401 P000.0310;19272 P000.0\
    311;23083 P000.0312;25703 P000.0313;26226 P000.0314;26335 P000.0315;27140 P000.0316;24568 P000\
    .0317;24940 P000.0318;24993 P000.0319;27346 P001.0320;27564 P001.0321;27878 P001.0322;28608 P0\
    01.0323;29291 P001.0324;27652 P001.0325;28728 P001.0326;27984 P001.0327;29434 P001.0328;29774 \
    P001.0329;29960 P001.0330;30040 P001.0331;30214 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05532 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (5538573) 67108864, degreeTerms% "05532 1;05537 -\
    1;16916 -1;17141 -1;18641 -1;18745 -1;18992 -1;19152 -1;22923 -1;23020 -1;22231 -1;22401 -1;22\
    961 -1;23083 -1;26115 -1;26226 -1;27062 -1;27140 -1;24872 -1;24940 -1;27308 -1;27346 -1;27787 \
    -1;27878 -1;29213 -1;29291 -1;28662 -1;28728 -1;29356 -1;29434 -1;29914 -1;29960 -1;30123 -1;3\
    0214 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05537 P000.0025;16916 P001.0365;17141 P000.0302;18641 P001.0334;18745 P000.0304;18992 P001.033\
    5;19152 P000.0306;22923 P001.0336;23020 P000.0308;22231 P001.0337;22401 P000.0310;22961 P001.0\
    338;23083 P000.0312;26115 P001.0339;26226 P000.0314;27062 P001.0340;27140 P000.0316;24872 P001\
    .0366;24940 P000.0318;27308 P001.0342;27346 P001.0320;27787 P001.0343;27878 P001.0322;29213 P0\
    01.0344;29291 P001.0324;28662 P001.0345;28728 P001.0326;29356 P001.0346;29434 P001.0328;29914 \
    P001.0347;29960 P001.0330;30123 P001.0348;30214 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05532 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (47267) 1048576, degreeTerms% "05532 1;05536 \
    -1;16938 -1;17171 -1;18641 -1;18745 -1;22187 -1;22363 -1;22923 -1;23020 -1;19112 -1;19272 \
    -1;22961 -1;23083 -1;26290 -1;26335 -1;27062 -1;27140 -1;24892 -1;24993 -1;27308 -1;27346 \
    -1;28542 -1;28608 -1;29213 -1;29291 -1;27942 -1;27984 -1;29356 -1;29434 -1;29997 -1;30040 \
    -1;30123 -1;30214 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05536 P000.0025;16938 P001.0349;17171 P000.0303;18641 P001.0334;18745 P000.0304;22187 P001.035\
    0;22363 P000.0307;22923 P001.0336;23020 P000.0308;19112 P001.0351;19272 P000.0311;22961 P001.0\
    338;23083 P000.0312;26290 R003.1109;26335 P000.0315;27062 P001.0340;27140 P000.0316;24892 P001\
    .0353;24993 P000.0319;27308 P001.0342;27346 P001.0320;28542 P001.0354;28608 P001.0323;29213 P0\
    01.0344;29291 P001.0324;27942 R003.1110;27984 P001.0327;29356 P001.0346;29434 P001.0328;29997 \
    P001.0356;30040 P001.0331;30123 P001.0348;30214 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05532 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-161903) 8388608, degreeTerms% "05532 1;0553\
    5 -1;18030 -1;18259 -1;18992 -1;19152 -1;22187 -1;22363 -1;22923 -1;23020 -1;25651 -1;2570\
    3 -1;26115 -1;26226 -1;26290 -1;26335 -1;27062 -1;27140 -1;27473 -1;27564 -1;27787 -1;2787\
    8 -1;28542 -1;28608 -1;29213 -1;29291 -1;29708 -1;29774 -1;29914 -1;29960 -1;29997 -1;3004\
    0 -1;30123 -1;30214 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05535 P000.0025;18030 P001.0357;18259 R003.1107;18992 P001.0335;19152 P000.0306;22187 P001.035\
    0;22363 P000.0307;22923 P001.0336;23020 P000.0308;25651 R003.1111;25703 P000.0313;26115 P001.0\
    339;26226 P000.0314;26290 R003.1109;26335 P000.0315;27062 P001.0340;27140 P000.0316;27473 P001\
    .0359;27564 P001.0321;27787 P001.0343;27878 P001.0322;28542 P001.0354;28608 P001.0323;29213 P0\
    01.0344;29291 P001.0324;29708 P001.0360;29774 P001.0329;29914 P001.0347;29960 P001.0330;29997 \
    P001.0356;30040 P001.0331;30123 P001.0348;30214 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05532 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2479795) 33554432, degreeTerms% "05532 1;05\
    534 -1;18097 -1;18314 -1;22231 -1;22401 -1;19112 -1;19272 -1;22961 -1;23083 -1;25651 -1;25\
    703 -1;26115 -1;26226 -1;26290 -1;26335 -1;27062 -1;27140 -1;27617 -1;27652 -1;28662 -1;28\
    728 -1;27942 -1;27984 -1;29356 -1;29434 -1;29708 -1;29774 -1;29914 -1;29960 -1;29997 -1;30\
    040 -1;30123 -1;30214 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05534 P000.0025;18097 P001.0361;18314 P000.0309;22231 P001.0337;22401 P000.0310;19112 P001.035\
    1;19272 P000.0311;22961 P001.0338;23083 P000.0312;25651 R003.1111;25703 P000.0313;26115 P001.0\
    339;26226 P000.0314;26290 R003.1109;26335 P000.0315;27062 P001.0340;27140 P000.0316;27617 R003\
    .1112;27652 P001.0325;28662 P001.0345;28728 P001.0326;27942 R003.1110;27984 P001.0327;29356 P0\
    01.0346;29434 P001.0328;29708 P001.0360;29774 P001.0329;29914 P001.0347;29960 P001.0330;29997 \
    P001.0356;30040 P001.0331;30123 P001.0348;30214 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05532 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1233987) 67108864, degreeTerms% "05532 1;05\
    533 -1;24486 -1;24568 -1;24872 -1;24940 -1;24892 -1;24993 -1;27308 -1;27346 -1;27473 -1;27\
    564 -1;27787 -1;27878 -1;28542 -1;28608 -1;29213 -1;29291 -1;27617 -1;27652 -1;28662 -1;28\
    728 -1;27942 -1;27984 -1;29356 -1;29434 -1;29708 -1;29774 -1;29914 -1;29960 -1;29997 -1;30\
    040 -1;30123 -1;30214 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05533 P000.0025;24486 P001.0363;24568 P000.0317;24872 P001.0366;24940 P000.0318;24892 P001.035\
    3;24993 P000.0319;27308 P001.0342;27346 P001.0320;27473 P001.0359;27564 P001.0321;27787 P001.0\
    343;27878 P001.0322;28542 P001.0354;28608 P001.0323;29213 P001.0344;29291 P001.0324;27617 R003\
    .1112;27652 P001.0325;28662 P001.0345;28728 P001.0326;27942 R003.1110;27984 P001.0327;29356 P0\
    01.0346;29434 P001.0328;29708 P001.0360;29774 P001.0329;29914 P001.0347;29960 P001.0330;29997 \
    P001.0356;30040 P001.0331;30123 P001.0348;30214 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02635 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-165497) 16777216, degreeTerms% "02635 1;02640 \
    -1;05545 -1;07653 -1;07787 -1;10536 -1;09618 -1;10626 -1;12880 -1;13728 -1;09910 -1;13110 -1;1\
    1175 -1;13938 -1;13462 -1;13969 -1;14832 -1;15074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02640 P000.0000;05545 P000.0025;07653 P000.0026;07787 P000.0027;10536 P000.0028;09618 P000.000\
    2;10626 P000.0004;12880 P000.0006;13728 P000.0008;09910 P000.0018;13110 P000.0020;11175 P000.0\
    022;13938 P000.0024;13462 P000.0010;13969 P000.0012;14832 P000.0014;15074 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02635 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1950445) 67108864, degreeTerms% "02635 1;0\
    2639 -1;05649 -1;07653 -1;09711 -1;10536 -1;07825 -1;10626 -1;12964 -1;13728 -1;10033 -1;1\
    3110 -1;13572 -1;13938 -1;11199 -1;13969 -1;14860 -1;15074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02639 P000.0000;05649 P000.0029;07653 P000.0026;09711 P000.0030;10536 P000.0028;07825 P000.000\
    3;10626 P000.0004;12964 P000.0007;13728 P000.0008;10033 P000.0019;13110 P000.0020;13572 P000.0\
    023;13938 P000.0024;11199 P000.0011;13969 P000.0012;14860 P000.0015;15074 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02635 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-4799231) 67108864, degreeTerms% "02635 1;0\
    2638 -1;06387 -1;07787 -1;09711 -1;10536 -1;12547 -1;12880 -1;12964 -1;13728 -1;10404 -1;1\
    1175 -1;13572 -1;13938 -1;14679 -1;14832 -1;14860 -1;15074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02638 P000.0000;06387 P000.0032;07787 P000.0027;09711 P000.0030;10536 P000.0028;12547 P000.004\
    3;12880 P000.0006;12964 P000.0007;13728 P000.0008;10404 P000.0021;11175 P000.0022;13572 P000.0\
    023;13938 P000.0024;14679 P000.0013;14832 P000.0014;14860 P000.0015;15074 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02635 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1390081) 33554432, degreeTerms% "02635 1;0\
    2637 -1;06211 -1;09618 -1;07825 -1;10626 -1;12547 -1;12880 -1;12964 -1;13728 -1;10278 -1;1\
    3462 -1;11199 -1;13969 -1;14679 -1;14832 -1;14860 -1;15074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02637 P000.0000;06211 P000.0001;09618 P000.0002;07825 P000.0003;10626 P000.0004;12547 P000.004\
    3;12880 P000.0006;12964 P000.0007;13728 P000.0008;10278 P000.0009;13462 P000.0010;11199 P000.0\
    011;13969 P000.0012;14679 P000.0013;14832 P000.0014;14860 P000.0015;15074 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02635 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3000931) 67108864, degreeTerms% "02635 1;0\
    2636 -1;08318 -1;09910 -1;10033 -1;13110 -1;10404 -1;11175 -1;13572 -1;13938 -1;10278 -1;1\
    3462 -1;11199 -1;13969 -1;14679 -1;14832 -1;14860 -1;15074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02636 P000.0000;08318 P000.0017;09910 P000.0018;10033 P000.0019;13110 P000.0020;10404 P000.002\
    1;11175 P000.0022;13572 P000.0023;13938 P000.0024;10278 P000.0009;13462 P000.0010;11199 P000.0\
    011;13969 P000.0012;14679 P000.0013;14832 P000.0014;14860 P000.0015;15074 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05539 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (570301) 33554432, degreeTerms% "05539 1;05545 -\
    1;16354 -1;17142 -1;17179 -1;18755 -1;18252 -1;19153 -1;22365 -1;23031 -1;18315 -1;22413 -1;19\
    275 -1;23094 -1;25695 -1;26237 -1;26346 -1;27141 -1;24578 -1;24950 -1;25004 -1;27347 -1;27574 \
    -1;27889 -1;28609 -1;29292 -1;27662 -1;28739 -1;27995 -1;29446 -1;29775 -1;29961 -1;30051 -1;3\
    0215 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05545 P000.0025;16354 P000.0301;17142 P000.0302;17179 P000.0303;18755 P000.0304;18252 P000.030\
    5;19153 P000.0306;22365 P000.0307;23031 P000.0308;18315 P000.0309;22413 P000.0310;19275 P000.0\
    311;23094 P000.0312;25695 P001.0364;26237 P000.0314;26346 P000.0315;27141 P000.0316;24578 P000\
    .0317;24950 P000.0318;25004 P000.0319;27347 P001.0320;27574 P001.0321;27889 P001.0322;28609 P0\
    01.0323;29292 P001.0324;27662 P001.0325;28739 P001.0326;27995 P001.0327;29446 P001.0328;29775 \
    P001.0329;29961 P001.0330;30051 P001.0331;30215 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05872


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05539 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (2204027) 67108864, degreeTerms% "05539 1;05544 -\
    1;16917 -1;17142 -1;18642 -1;18755 -1;18993 -1;19153 -1;22924 -1;23031 -1;22243 -1;22413 -1;22\
    974 -1;23094 -1;26116 -1;26237 -1;27063 -1;27141 -1;24873 -1;24950 -1;27309 -1;27347 -1;27788 \
    -1;27889 -1;29214 -1;29292 -1;28673 -1;28739 -1;29368 -1;29446 -1;29915 -1;29961 -1;30124 -1;3\
    0215 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05544 P000.0025;16917 P001.0365;17142 P000.0302;18642 P001.0334;18755 P000.0304;18993 P001.033\
    5;19153 P000.0306;22924 P001.0336;23031 P000.0308;22243 P001.0337;22413 P000.0310;22974 P001.0\
    338;23094 P000.0312;26116 P001.0339;26237 P000.0314;27063 P001.0340;27141 P000.0316;24873 R003\
    .1113;24950 P000.0318;27309 R003.1114;27347 P001.0320;27788 R003.1108;27889 P001.0322;29214 P0\
    01.0344;29292 P001.0324;28673 P001.0345;28739 P001.0326;29368 P001.0346;29446 P001.0328;29915 \
    P001.0347;29961 P001.0330;30124 P001.0348;30215 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05539 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (582407) 33554432, degreeTerms% "05539 1;0554\
    3 -1;16948 -1;17179 -1;18642 -1;18755 -1;22190 -1;22365 -1;22924 -1;23031 -1;19115 -1;1927\
    5 -1;22974 -1;23094 -1;26292 -1;26346 -1;27063 -1;27141 -1;24910 -1;25004 -1;27309 -1;2734\
    7 -1;28543 -1;28609 -1;29214 -1;29292 -1;27944 -1;27995 -1;29368 -1;29446 -1;30008 -1;3005\
    1 -1;30124 -1;30215 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05543 P000.0025;16948 P001.0349;17179 P000.0303;18642 P001.0334;18755 P000.0304;22190 P001.035\
    0;22365 P000.0307;22924 P001.0336;23031 P000.0308;19115 P001.0351;19275 P000.0311;22974 P001.0\
    338;23094 P000.0312;26292 P001.0352;26346 P000.0315;27063 P001.0340;27141 P000.0316;24910 P001\
    .0353;25004 P000.0319;27309 R003.1114;27347 P001.0320;28543 P001.0354;28609 P001.0323;29214 P0\
    01.0344;29292 P001.0324;27944 R003.1110;27995 P001.0327;29368 P001.0346;29446 P001.0328;30008 \
    P001.0356;30051 P001.0331;30124 P001.0348;30215 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05539 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-358969) 16777216, degreeTerms% "05539 1;05542 -\
    1;18019 -1;18252 -1;18993 -1;19153 -1;22190 -1;22365 -1;22924 -1;23031 -1;25641 -1;25695 -1;26\
    116 -1;26237 -1;26292 -1;26346 -1;27063 -1;27141 -1;27474 -1;27574 -1;27788 -1;27889 -1;28543 \
    -1;28609 -1;29214 -1;29292 -1;29709 -1;29775 -1;29915 -1;29961 -1;30008 -1;30051 -1;30124 -1;3\
    0215 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05542 P000.0025;18019 P001.0357;18252 P000.0305;18993 P001.0335;19153 P000.0306;22190 P001.035\
    0;22365 P000.0307;22924 P001.0336;23031 P000.0308;25641 R003.1111;25695 P001.0364;26116 P001.0\
    339;26237 P000.0314;26292 P001.0352;26346 P000.0315;27063 P001.0340;27141 P000.0316;27474 P001\
    .0359;27574 P001.0321;27788 R003.1108;27889 P001.0322;28543 P001.0354;28609 P001.0323;29214 P0\
    01.0344;29292 P001.0324;29709 P001.0360;29775 P001.0329;29915 P001.0347;29961 P001.0330;30008 \
    P001.0356;30051 P001.0331;30124 P001.0348;30215 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05539 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-499093) 16777216, degreeTerms% "05539 1;05541 -\
    1;18098 -1;18315 -1;22243 -1;22413 -1;19115 -1;19275 -1;22974 -1;23094 -1;25641 -1;25695 -1;26\
    116 -1;26237 -1;26292 -1;26346 -1;27063 -1;27141 -1;27619 -1;27662 -1;28673 -1;28739 -1;27944 \
    -1;27995 -1;29368 -1;29446 -1;29709 -1;29775 -1;29915 -1;29961 -1;30008 -1;30051 -1;30124 -1;3\
    0215 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05541 P000.0025;18098 P001.0361;18315 P000.0309;22243 P001.0337;22413 P000.0310;19115 P001.035\
    1;19275 P000.0311;22974 P001.0338;23094 P000.0312;25641 R003.1111;25695 P001.0364;26116 P001.0\
    339;26237 P000.0314;26292 P001.0352;26346 P000.0315;27063 P001.0340;27141 P000.0316;27619 R003\
    .1112;27662 P001.0325;28673 P001.0345;28739 P001.0326;27944 R003.1110;27995 P001.0327;29368 P0\
    01.0346;29446 P001.0328;29709 P001.0360;29775 P001.0329;29915 P001.0347;29961 P001.0330;30008 \
    P001.0356;30051 P001.0331;30124 P001.0348;30215 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05539 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1157827) 67108864, degreeTerms% "05539 1;05\
    540 -1;24495 -1;24578 -1;24873 -1;24950 -1;24910 -1;25004 -1;27309 -1;27347 -1;27474 -1;27\
    574 -1;27788 -1;27889 -1;28543 -1;28609 -1;29214 -1;29292 -1;27619 -1;27662 -1;28673 -1;28\
    739 -1;27944 -1;27995 -1;29368 -1;29446 -1;29709 -1;29775 -1;29915 -1;29961 -1;30008 -1;30\
    051 -1;30124 -1;30215 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05540 P000.0025;24495 P001.0363;24578 P000.0317;24873 R003.1113;24950 P000.0318;24910 P001.035\
    3;25004 P000.0319;27309 R003.1114;27347 P001.0320;27474 P001.0359;27574 P001.0321;27788 R003.1\
    108;27889 P001.0322;28543 P001.0354;28609 P001.0323;29214 P001.0344;29292 P001.0324;27619 R003\
    .1112;27662 P001.0325;28673 P001.0345;28739 P001.0326;27944 R003.1110;27995 P001.0327;29368 P0\
    01.0346;29446 P001.0328;29709 P001.0360;29775 P001.0329;29915 P001.0347;29961 P001.0330;30008 \
    P001.0356;30051 P001.0331;30124 P001.0348;30215 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02656 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-17987) 16777216, degreeTerms% "02656 1;0266\
    1 -1;05552 -1;07660 -1;07761 -1;10543 -1;09630 -1;10640 -1;12893 -1;13735 -1;09819 -1;1307\
    4 -1;11094 -1;13906 -1;13502 -1;13996 -1;14793 -1;15081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02661 P000.0000;05552 P000.0025;07660 P000.0026;07761 P000.0027;10543 P000.0028;09630 P000.000\
    2;10640 P000.0004;12893 P000.0006;13735 P000.0008;09819 P000.0018;13074 P000.0020;11094 P000.0\
    022;13906 P000.0024;13502 P000.0010;13996 P000.0012;14793 P000.0014;15081 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02656 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (910923) 33554432, degreeTerms% "02656 1;0266\
    0 -1;05656 -1;07660 -1;09718 -1;10543 -1;07838 -1;10640 -1;12970 -1;13735 -1;09998 -1;1307\
    4 -1;13532 -1;13906 -1;11219 -1;13996 -1;14866 -1;15081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02660 P000.0000;05656 P000.0029;07660 P000.0026;09718 P000.0030;10543 P000.0028;07838 P000.000\
    3;10640 P000.0004;12970 P000.0007;13735 P000.0008;09998 P000.0019;13074 P000.0020;13532 P000.0\
    023;13906 P000.0024;11219 P000.0011;13996 P000.0012;14866 P000.0031;15081 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02656 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1050359) 16777216, degreeTerms% "02656 1;02659 \
    -1;06373 -1;07761 -1;09718 -1;10543 -1;12555 -1;12893 -1;12970 -1;13735 -1;10371 -1;11094 -1;1\
    3532 -1;13906 -1;14665 -1;14793 -1;14866 -1;15081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02659 P000.0000;06373 P000.0032;07761 P000.0027;09718 P000.0030;10543 P000.0028;12555 P000.000\
    5;12893 P000.0006;12970 P000.0007;13735 P000.0008;10371 P000.0021;11094 P000.0022;13532 P000.0\
    023;13906 P000.0024;14665 P000.0033;14793 P000.0014;14866 P000.0031;15081 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02656 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1155707) 33554432, degreeTerms% "02656 1;02658 \
    -1;06253 -1;09630 -1;07838 -1;10640 -1;12555 -1;12893 -1;12970 -1;13735 -1;10296 -1;13502 -1;1\
    1219 -1;13996 -1;14665 -1;14793 -1;14866 -1;15081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02658 P000.0000;06253 P000.0001;09630 P000.0002;07838 P000.0003;10640 P000.0004;12555 P000.000\
    5;12893 P000.0006;12970 P000.0007;13735 P000.0008;10296 P000.0034;13502 P000.0010;11219 P000.0\
    011;13996 P000.0012;14665 P000.0033;14793 P000.0014;14866 P000.0031;15081 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02656 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1990949) 67108864, degreeTerms% "02656 1;02657 \
    -1;08258 -1;09819 -1;09998 -1;13074 -1;10371 -1;11094 -1;13532 -1;13906 -1;10296 -1;13502 -1;1\
    1219 -1;13996 -1;14665 -1;14793 -1;14866 -1;15081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02657 P000.0000;08258 P000.0017;09819 P000.0018;09998 P000.0019;13074 P000.0020;10371 P000.002\
    1;11094 P000.0022;13532 P000.0023;13906 P000.0024;10296 P000.0034;13502 P000.0010;11219 P000.0\
    011;13996 P000.0012;14665 P000.0033;14793 P000.0014;14866 P000.0031;15081 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05546 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1341581) 33554432, degreeTerms% "05546 1;0\
    5552 -1;16355 -1;17143 -1;17174 -1;18756 -1;18254 -1;19155 -1;22367 -1;23032 -1;18300 -1;2\
    2406 -1;19261 -1;23088 -1;25697 -1;26238 -1;26338 -1;27142 -1;24579 -1;24952 -1;24998 -1;2\
    7348 -1;27576 -1;27891 -1;28610 -1;29293 -1;27655 -1;28731 -1;27987 -1;29437 -1;29776 -1;2\
    9962 -1;30043 -1;30216 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05552 P000.0025;16355 P000.0301;17143 P000.0302;17174 P000.0303;18756 P000.0304;18254 P000.030\
    5;19155 P000.0306;22367 P000.0307;23032 P000.0308;18300 P000.0309;22406 P000.0310;19261 P000.0\
    311;23088 P000.0312;25697 P001.0364;26238 P000.0314;26338 P000.0315;27142 P000.0316;24579 P000\
    .0317;24952 P000.0318;24998 R003.1116;27348 R003.1117;27576 P001.0321;27891 P001.0322;28610 P0\
    01.0323;29293 P001.0324;27655 P001.0325;28731 P001.0326;27987 P001.0327;29437 P001.0328;29776 \
    P001.0329;29962 P001.0330;30043 P001.0331;30216 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05546 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2000881) 67108864, degreeTerms% "05546 1;0\
    5551 -1;16918 -1;17143 -1;18643 -1;18756 -1;18994 -1;19155 -1;22925 -1;23032 -1;22236 -1;2\
    2406 -1;22966 -1;23088 -1;26117 -1;26238 -1;27064 -1;27142 -1;24875 -1;24952 -1;27311 -1;2\
    7348 -1;27790 -1;27891 -1;29215 -1;29293 -1;28665 -1;28731 -1;29359 -1;29437 -1;29916 -1;2\
    9962 -1;30125 -1;30216 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05551 P000.0025;16918 P001.0365;17143 P000.0302;18643 P001.0334;18756 P000.0304;18994 P001.033\
    5;19155 P000.0306;22925 P001.0336;23032 P000.0308;22236 P001.0337;22406 P000.0310;22966 P001.0\
    338;23088 P000.0312;26117 P001.0339;26238 P000.0314;27064 P001.0340;27142 P000.0316;24875 R003\
    .1113;24952 P000.0318;27311 R003.1114;27348 R003.1117;27790 R003.1108;27891 P001.0322;29215 P0\
    01.0344;29293 P001.0324;28665 P001.0345;28731 P001.0326;29359 P001.0346;29437 P001.0328;29916 \
    P001.0347;29962 P001.0330;30125 P001.0348;30216 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05546 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (939911) 67108864, degreeTerms% "05546 1;05550 -\
    1;16942 -1;17174 -1;18643 -1;18756 -1;22191 -1;22367 -1;22925 -1;23032 -1;19100 -1;19261 -1;22\
    966 -1;23088 -1;26284 -1;26338 -1;27064 -1;27142 -1;24904 -1;24998 -1;27311 -1;27348 -1;28544 \
    -1;28610 -1;29215 -1;29293 -1;27937 -1;27987 -1;29359 -1;29437 -1;30000 -1;30043 -1;30125 -1;3\
    0216 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05550 P000.0025;16942 P001.0349;17174 P000.0303;18643 P001.0334;18756 P000.0304;22191 P001.035\
    0;22367 P000.0307;22925 P001.0336;23032 P000.0308;19100 P001.0351;19261 P000.0311;22966 P001.0\
    338;23088 P000.0312;26284 P001.0352;26338 P000.0315;27064 P001.0340;27142 P000.0316;24904 P001\
    .0353;24998 R003.1116;27311 R003.1114;27348 R003.1117;28544 P001.0354;28610 P001.0323;29215 P0\
    01.0344;29293 P001.0324;27937 P001.0355;27987 P001.0327;29359 P001.0346;29437 P001.0328;30000 \
    P001.0356;30043 P001.0331;30125 P001.0348;30216 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05546 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1680221) 67108864, degreeTerms% "05546 1;0\
    5549 -1;18021 -1;18254 -1;18994 -1;19155 -1;22191 -1;22367 -1;22925 -1;23032 -1;25642 -1;2\
    5697 -1;26117 -1;26238 -1;26284 -1;26338 -1;27064 -1;27142 -1;27476 -1;27576 -1;27790 -1;2\
    7891 -1;28544 -1;28610 -1;29215 -1;29293 -1;29710 -1;29776 -1;29916 -1;29962 -1;30000 -1;3\
    0043 -1;30125 -1;30216 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05549 P000.0025;18021 P001.0357;18254 P000.0305;18994 P001.0335;19155 P000.0306;22191 P001.035\
    0;22367 P000.0307;22925 P001.0336;23032 P000.0308;25642 P001.0358;25697 P001.0364;26117 P001.0\
    339;26238 P000.0314;26284 P001.0352;26338 P000.0315;27064 P001.0340;27142 P000.0316;27476 P001\
    .0359;27576 P001.0321;27790 R003.1108;27891 P001.0322;28544 P001.0354;28610 P001.0323;29215 P0\
    01.0344;29293 P001.0324;29710 P001.0360;29776 P001.0329;29916 P001.0347;29962 P001.0330;30000 \
    P001.0356;30043 P001.0331;30125 P001.0348;30216 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05546 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2326971) 67108864, degreeTerms% "05546 1;0\
    5548 -1;18085 -1;18300 -1;22236 -1;22406 -1;19100 -1;19261 -1;22966 -1;23088 -1;25642 -1;2\
    5697 -1;26117 -1;26238 -1;26284 -1;26338 -1;27064 -1;27142 -1;27613 -1;27655 -1;28665 -1;2\
    8731 -1;27937 -1;27987 -1;29359 -1;29437 -1;29710 -1;29776 -1;29916 -1;29962 -1;30000 -1;3\
    0043 -1;30125 -1;30216 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05548 P000.0025;18085 P001.0361;18300 P000.0309;22236 P001.0337;22406 P000.0310;19100 P001.035\
    1;19261 P000.0311;22966 P001.0338;23088 P000.0312;25642 P001.0358;25697 P001.0364;26117 P001.0\
    339;26238 P000.0314;26284 P001.0352;26338 P000.0315;27064 P001.0340;27142 P000.0316;27613 P001\
    .0362;27655 P001.0325;28665 P001.0345;28731 P001.0326;27937 P001.0355;27987 P001.0327;29359 P0\
    01.0346;29437 P001.0328;29710 P001.0360;29776 P001.0329;29916 P001.0347;29962 P001.0330;30000 \
    P001.0356;30043 P001.0331;30125 P001.0348;30216 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05546 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1090799) 33554432, degreeTerms% "05546 1;0\
    5547 -1;24496 -1;24579 -1;24875 -1;24952 -1;24904 -1;24998 -1;27311 -1;27348 -1;27476 -1;2\
    7576 -1;27790 -1;27891 -1;28544 -1;28610 -1;29215 -1;29293 -1;27613 -1;27655 -1;28665 -1;2\
    8731 -1;27937 -1;27987 -1;29359 -1;29437 -1;29710 -1;29776 -1;29916 -1;29962 -1;30000 -1;3\
    0043 -1;30125 -1;30216 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05547 P000.0025;24496 P001.0363;24579 P000.0317;24875 R003.1113;24952 P000.0318;24904 P001.035\
    3;24998 R003.1116;27311 R003.1114;27348 R003.1117;27476 P001.0359;27576 P001.0321;27790 R003.1\
    108;27891 P001.0322;28544 P001.0354;28610 P001.0323;29215 P001.0344;29293 P001.0324;27613 P001\
    .0362;27655 P001.0325;28665 P001.0345;28731 P001.0326;27937 P001.0355;27987 P001.0327;29359 P0\
    01.0346;29437 P001.0328;29710 P001.0360;29776 P001.0329;29916 P001.0347;29962 P001.0330;30000 \
    P001.0356;30043 P001.0331;30125 P001.0348;30216 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05872
end
end
end
