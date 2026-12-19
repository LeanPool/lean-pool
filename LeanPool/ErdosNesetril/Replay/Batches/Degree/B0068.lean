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
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R001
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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00511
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
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R002
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P005
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum2

public import LeanPool.ErdosNesetril.Replay.Keys.P000
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P004

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0068 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04352


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02488 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-862705) 33554432, degreeTerms% "02488 1;02490 -\
    1;06123 -1;07349 -1;09665 -1;10111 -1;12364 -1;12470 -1;12873 -1;13188 -1;09691 -1;10163 -1;12\
    907 -1;13266 -1;12959 -1;13318 -1;14531 -1;14592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02490 P003.1098;06123 P003.1099;07349 P003.1076;09665 P003.1091;10111 P003.1077;12364 P003.110\
    0;12470 P003.1080;12873 P003.1093;13188 P003.1081;09691 P003.1101;10163 P003.1084;12907 P003.1\
    095;13266 P003.1085;12959 P003.1102;13318 P003.1088;14531 P003.1097;14592 P003.1089"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-862705) 33554432, degreeTerms% "02488 1;02490 -\
    1;06123 -1;07349 -1;09665 -1;10111 -1;12364 -1;12470 -1;12873 -1;13188 -1;09691 -1;10163 -1;12\
    907 -1;13266 -1;12959 -1;13318 -1;14531 -1;14592 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02488 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-166241) 16777216, degreeTerms% "02488 1;02489 -\
    1;06199 -1;07384 -1;12388 -1;12485 -1;09691 -2;10163 -2;12907 -2;13266 -2;12959 -1;13318 -1;14\
    531 -1;14592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02489 P003.1073;06199 P003.1103;07384 P003.1082;12388 P003.1094;12485 P003.1083;09691 P003.110\
    1;10163 P003.1084;12907 P003.1095;13266 P003.1085;09691 P003.1104;10163 P003.1086;12907 P003.1\
    096;13266 P003.1087;12959 P003.1102;13318 P003.1088;14531 P003.1097;14592 P003.1089"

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
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04880 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-741593) 67108864, degreeTerms% "04880 1;04885 -\
    1;16208 -1;16839 -1;16844 -2;18352 -2;21738 -1;22443 -1;16851 -1;21742 -1;18362 -2;22457 -2;22\
    466 -1;24444 -1;24459 -1;24607 -1;24612 -2;25033 -2;25285 -1;25546 -1;24619 -1;25292 -1;25040 \
    -2;25555 -2;25563 -1;25614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04885 P003.1074;16208 R001.0543;16839 R001.0544;16844 R001.0545;18352 R001.0546;16844 R001.054\
    7;18352 R001.0548;21738 R001.0549;22443 R001.0550;16851 R001.0551;21742 R001.0552;18362 R001.0\
    553;22457 R001.0554;18362 R001.0555;22457 R001.0556;22466 R001.0557;24444 R001.0558;24459 R001\
    .0620;24607 R001.0560;24612 R001.0561;25033 R001.0562;24612 R001.0563;25033 R001.0564;25285 R0\
    01.0565;25546 R001.0566;24619 R001.0567;25292 R001.0568;25040 R001.0569;25555 R001.0570;25040 \
    R001.0571;25555 R001.0572;25563 R001.0573;25614 R001.0574"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04880 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (107809) 8388608, degreeTerms% "04880 1;0488\
    4 -1;16750 -1;16839 -1;18260 -2;18352 -2;22364 -1;22443 -1;21718 -1;21742 -1;22370 -2;2245\
    7 -2;24420 -1;24444 -1;24569 -1;24607 -1;24995 -2;25033 -2;25488 -1;25546 -1;25252 -1;2529\
    2 -1;25497 -2;25555 -2;25595 -1;25614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04884 P003.1074;16750 R001.0575;16839 R001.0544;18260 R001.0576;18352 R001.0546;18260 R001.057\
    7;18352 R001.0548;22364 R001.0578;22443 R001.0550;21718 R001.0579;21742 R001.0552;22370 R001.0\
    580;22457 R001.0554;22370 R001.0581;22457 R001.0556;24420 R001.0582;24444 R001.0558;24569 R001\
    .0583;24607 R001.0560;24995 R001.0584;25033 R001.0562;24995 R001.0585;25033 R001.0564;25488 R0\
    01.0586;25546 R001.0566;25252 R001.0587;25292 R001.0568;25497 R001.0588;25555 R001.0570;25497 \
    R001.0589;25555 R001.0572;25595 R001.0590;25614 R001.0574"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04880 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-224707) 67108864, degreeTerms% "04880 1;04883 -\
    1;16755 -1;16844 -1;18260 -1;18352 -1;21713 -1;21738 -1;22364 -1;22443 -1;18265 -1;18362 -1;22\
    370 -1;22457 -1;22379 -1;22466 -1;24420 -1;24444 -1;24575 -1;24612 -1;24995 -1;25033 -1;25245 \
    -1;25285 -1;25488 -1;25546 -1;25002 -1;25040 -1;25497 -1;25555 -1;25505 -1;25563 -1;25595 -1;2\
    5614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04883 R001.0591;16755 R001.0592;16844 R001.0545;18260 R001.0576;18352 R001.0546;21713 R001.059\
    3;21738 R001.0549;22364 R001.0578;22443 R001.0550;18265 R001.0594;18362 R001.0553;22370 R001.0\
    580;22457 R001.0554;22379 R001.0595;22466 R001.0557;24420 R001.0582;24444 R001.0558;24575 R001\
    .0596;24612 R001.0561;24995 R001.0584;25033 R001.0562;25245 R001.0597;25285 R001.0565;25488 R0\
    01.0586;25546 R001.0566;25002 R001.0598;25040 R001.0569;25497 R001.0588;25555 R001.0570;25505 \
    R001.0599;25563 R001.0573;25595 R001.0590;25614 R001.0574"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-224707) 67108864, degreeTerms% "04880 1;04883 -\
    1;16755 -1;16844 -1;18260 -1;18352 -1;21713 -1;21738 -1;22364 -1;22443 -1;18265 -1;18362 -1;22\
    370 -1;22457 -1;22379 -1;22466 -1;24420 -1;24444 -1;24575 -1;24612 -1;24995 -1;25033 -1;25245 \
    -1;25285 -1;25488 -1;25546 -1;25002 -1;25040 -1;25497 -1;25555 -1;25505 -1;25563 -1;25595 -1;2\
    5614 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04880 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1897) 4194304, degreeTerms% "04880 1;04882 \
    -1;16762 -1;16851 -1;21718 -1;21742 -1;18265 -2;18362 -2;22370 -2;22457 -2;22379 -1;22466 \
    -1;24420 -1;24444 -1;24588 -1;24619 -1;25252 -1;25292 -1;25002 -2;25040 -2;25497 -2;25555 \
    -2;25505 -1;25563 -1;25595 -1;25614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04882 P003.1074;16762 R001.0600;16851 R001.0551;21718 R001.0579;21742 R001.0552;18265 R001.059\
    4;18362 R001.0553;22370 R001.0580;22457 R001.0554;18265 R001.0601;18362 R001.0555;22370 R001.0\
    581;22457 R001.0556;22379 R001.0595;22466 R001.0557;24420 R001.0582;24444 R001.0558;24588 R001\
    .0602;24619 R001.0567;25252 R001.0587;25292 R001.0568;25002 R001.0598;25040 R001.0569;25497 R0\
    01.0588;25555 R001.0570;25002 R001.0603;25040 R001.0571;25497 R001.0589;25555 R001.0572;25505 \
    R001.0599;25563 R001.0573;25595 R001.0590;25614 R001.0574"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04880 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (269719) 33554432, degreeTerms% "04880 1;0488\
    1 -1;24143 -1;24459 -1;24569 -1;24607 -1;24575 -2;24612 -2;24995 -2;25033 -2;25245 -1;2528\
    5 -1;25488 -1;25546 -1;24588 -1;24619 -1;25252 -1;25292 -1;25002 -2;25040 -2;25497 -2;2555\
    5 -2;25505 -1;25563 -1;25595 -1;25614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04881 P003.1074;24143 R001.0604;24459 R001.0620;24569 R001.0583;24607 R001.0560;24575 R001.059\
    6;24612 R001.0561;24995 R001.0584;25033 R001.0562;24575 R001.0605;24612 R001.0563;24995 R001.0\
    585;25033 R001.0564;25245 R001.0597;25285 R001.0565;25488 R001.0586;25546 R001.0566;24588 R001\
    .0602;24619 R001.0567;25252 R001.0587;25292 R001.0568;25002 R001.0598;25040 R001.0569;25497 R0\
    01.0588;25555 R001.0570;25002 R001.0603;25040 R001.0571;25497 R001.0589;25555 R001.0572;25505 \
    R001.0599;25563 R001.0573;25595 R001.0590;25614 R001.0574"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04886 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-272877) 16777216, degreeTerms% "04886 1;04889 -\
    1;16209 -1;16852 -4;18365 -4;21745 -2;22467 -4;24445 -1;24455 -1;24614 -4;25042 -4;25294 -2;25\
    564 -4;25615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04889 P003.1074;16209 R001.0543;16852 R001.0544;16852 R001.0545;18365 R001.0546;16852 R001.054\
    7;18365 R001.0548;21745 R001.0549;22467 R001.0550;16852 R001.0551;21745 R001.0552;18365 R001.0\
    553;22467 R001.0554;18365 R001.0555;22467 R001.0556;22467 R001.0557;24445 R001.0558;24455 R001\
    .0619;24614 R001.0560;24614 R001.0561;25042 R001.0562;24614 R001.0563;25042 R001.0564;25294 R0\
    01.0565;25564 R001.0566;24614 R001.0612;25294 R001.0568;25042 R001.0569;25564 R001.0570;25042 \
    R001.0571;25564 R001.0572;25564 R001.0573;25615 R001.0574"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04886 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (101841) 67108864, degreeTerms% "04886 1;04888 -\
    1;16763 -1;16852 -1;18268 -2;18365 -2;22380 -3;22467 -3;21722 -1;21745 -1;24421 -1;24445 -1;24\
    578 -1;24614 -1;25004 -2;25042 -2;25506 -3;25564 -3;25254 -1;25294 -1;25596 -1;25615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04888 R001.0615;16763 R001.0575;16852 R001.0544;18268 R001.0576;18365 R001.0546;18268 R001.057\
    7;18365 R001.0548;22380 R001.0578;22467 R001.0550;21722 R001.0579;21745 R001.0552;22380 R001.0\
    580;22467 R001.0554;22380 R001.0581;22467 R001.0556;24421 R001.0582;24445 R001.0558;24578 R001\
    .0583;24614 R001.0560;25004 R001.0584;25042 R001.0562;25004 R001.0585;25042 R001.0564;25506 R0\
    01.0586;25564 R001.0566;25254 R001.0587;25294 R001.0568;25506 R001.0588;25564 R001.0570;25506 \
    R001.0589;25564 R001.0572;25596 R001.0590;25615 R001.0574"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04886 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (101841) 67108864, degreeTerms% "04886 1;04888 -\
    1;16763 -1;16852 -1;18268 -2;18365 -2;21722 -1;21745 -1;22380 -3;22467 -3;24421 -1;24445 -1;24\
    578 -1;24614 -1;25004 -2;25042 -2;25254 -1;25294 -1;25506 -3;25564 -3;25596 -1;25615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04888 R001.0615;16763 R001.0575;16852 R001.0544;18268 R001.0576;18365 R001.0546;18268 R001.057\
    7;18365 R001.0548;22380 R001.0578;22467 R001.0550;21722 R001.0579;21745 R001.0552;22380 R001.0\
    580;22467 R001.0554;22380 R001.0581;22467 R001.0556;24421 R001.0582;24445 R001.0558;24578 R001\
    .0583;24614 R001.0560;25004 R001.0584;25042 R001.0562;25004 R001.0585;25042 R001.0564;25506 R0\
    01.0586;25564 R001.0566;25254 R001.0587;25294 R001.0568;25506 R001.0588;25564 R001.0570;25506 \
    R001.0589;25564 R001.0572;25596 R001.0590;25615 R001.0574"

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

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (101841) 67108864, degreeTerms% "04886 1;04888 -\
    1;16763 -1;16852 -1;18268 -2;18365 -2;21722 -1;21745 -1;22380 -3;22467 -3;24421 -1;24445 -1;24\
    578 -1;24614 -1;25004 -2;25042 -2;25254 -1;25294 -1;25506 -3;25564 -3;25596 -1;25615 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04886 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (101841) 67108864, degreeTerms% "04886 1;04888 -\
    1;16763 -1;16852 -1;21722 -1;21745 -1;18268 -2;18365 -2;22380 -3;22467 -3;24421 -1;24445 -1;24\
    578 -1;24614 -1;25254 -1;25294 -1;25004 -2;25042 -2;25506 -3;25564 -3;25596 -1;25615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04888 R001.0615;16763 R001.0575;16852 R001.0544;18268 R001.0576;18365 R001.0546;18268 R001.057\
    7;18365 R001.0548;22380 R001.0578;22467 R001.0550;21722 R001.0579;21745 R001.0552;22380 R001.0\
    580;22467 R001.0554;22380 R001.0581;22467 R001.0556;24421 R001.0582;24445 R001.0558;24578 R001\
    .0583;24614 R001.0560;25004 R001.0584;25042 R001.0562;25004 R001.0585;25042 R001.0564;25506 R0\
    01.0586;25564 R001.0566;25254 R001.0587;25294 R001.0568;25506 R001.0588;25564 R001.0570;25506 \
    R001.0589;25564 R001.0572;25596 R001.0590;25615 R001.0574"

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
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04886 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3501) 524288, degreeTerms% "04886 1;04887 -1;2\
    4132 -1;24455 -1;24578 -4;24614 -4;25004 -4;25042 -4;25254 -2;25294 -2;25506 -4;25564 -4;2559\
    6 -1;25615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04887 P003.1074;24132 R001.0604;24455 R001.0619;24578 R001.0583;24614 R001.0560;24578 R001.059\
    6;24614 R001.0561;25004 R001.0584;25042 R001.0562;24578 R001.0605;24614 R001.0563;25004 R001.0\
    585;25042 R001.0564;25254 R001.0597;25294 R001.0565;25506 R001.0586;25564 R001.0566;24578 R001\
    .0602;24614 R001.0612;25254 R001.0587;25294 R001.0568;25004 R001.0598;25042 R001.0569;25506 R0\
    01.0588;25564 R001.0570;25004 R001.0603;25042 R001.0571;25506 R001.0589;25564 R001.0572;25506 \
    R001.0599;25564 R001.0573;25596 R001.0590;25615 R001.0574"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04890 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-154027) 16777216, degreeTerms% "04890 1;04894 \
    -1;16211 -1;16853 -2;16854 -2;18367 -4;21746 -1;22469 -2;21747 -1;22471 -2;24447 -1;24459 -1;2\
    4617 -2;24619 -2;25045 -4;25297 -1;25568 -2;25298 -1;25569 -2;25617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04894 P003.1074;16211 R001.0543;16853 R001.0544;16854 R001.0545;18367 R001.0546;16854 R001.054\
    7;18367 R001.0548;21746 R001.0549;22469 R001.0550;16853 R001.0551;21747 R001.0552;18367 R001.0\
    610;22471 R001.0554;18367 R001.0611;22471 R001.0556;22469 R001.0557;24447 R001.0558;24459 R001\
    .0619;24617 R001.0560;24619 R001.0561;25045 R001.0562;24619 R001.0563;25045 R001.0564;25297 R0\
    01.0565;25568 R001.0566;24617 R001.0612;25298 R001.0568;25045 R001.0613;25569 R001.0570;25045 \
    R001.0614;25569 R001.0572;25568 R001.0573;25617 R001.0574"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04368


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04890 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-103177) 33554432, degreeTerms% "04890 1;04892 -\
    1;16764 -1;16853 -1;18270 -2;18367 -2;22382 -1;22469 -1;21724 -1;21747 -1;22384 -2;22471 -2;24\
    423 -1;24447 -1;24581 -1;24617 -1;25007 -2;25045 -2;25510 -1;25568 -1;25258 -1;25298 -1;25511 \
    -2;25569 -2;25598 -1;25617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04892 R001.0615;16764 R001.0575;16853 R001.0544;18270 R001.0576;18367 R001.0546;18270 R001.057\
    7;18367 R001.0548;22382 R001.0578;22469 R001.0550;21724 R001.0579;21747 R001.0552;22384 R001.0\
    580;22471 R001.0554;22384 R001.0581;22471 R001.0556;24423 R001.0582;24447 R001.0558;24581 R001\
    .0583;24617 R001.0560;25007 R001.0584;25045 R001.0562;25007 R001.0585;25045 R001.0564;25510 R0\
    01.0586;25568 R001.0566;25258 R001.0587;25298 R001.0568;25511 R001.0588;25569 R001.0570;25511 \
    R001.0589;25569 R001.0572;25598 R001.0590;25617 R001.0574"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04890 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (104183) 67108864, degreeTerms% "04890 1;0489\
    3 -1;16766 -1;16854 -1;18270 -2;18367 -2;21723 -1;21746 -1;22382 -2;22469 -2;22384 -1;2247\
    1 -1;24423 -1;24447 -1;24583 -1;24619 -1;25007 -2;25045 -2;25257 -1;25297 -1;25510 -2;2556\
    8 -2;25511 -1;25569 -1;25598 -1;25617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04893 R001.0591;16766 R001.0592;16854 R001.0545;18270 R001.0576;18367 R001.0546;21723 R001.059\
    3;21746 R001.0549;22382 R001.0578;22469 R001.0550;18270 R001.0616;18367 R001.0610;22384 R001.0\
    580;22471 R001.0554;22382 R001.0595;22469 R001.0557;24423 R001.0582;24447 R001.0558;24583 R001\
    .0596;24619 R001.0561;25007 R001.0584;25045 R001.0562;25257 R001.0597;25297 R001.0565;25510 R0\
    01.0586;25568 R001.0566;25007 R001.0617;25045 R001.0613;25511 R001.0588;25569 R001.0570;25510 \
    R001.0599;25568 R001.0573;25598 R001.0590;25617 R001.0574"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (104183) 67108864, degreeTerms% "04890 1;0489\
    3 -1;16766 -1;16854 -1;18270 -2;18367 -2;21723 -1;21746 -1;22382 -2;22469 -2;22384 -1;2247\
    1 -1;24423 -1;24447 -1;24583 -1;24619 -1;25007 -2;25045 -2;25257 -1;25297 -1;25510 -2;2556\
    8 -2;25511 -1;25569 -1;25598 -1;25617 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04890 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-103177) 33554432, degreeTerms% "04890 1;04892 -\
    1;16764 -1;16853 -1;21724 -1;21747 -1;18270 -2;18367 -2;22384 -2;22471 -2;22382 -1;22469 -1;24\
    423 -1;24447 -1;24581 -1;24617 -1;25258 -1;25298 -1;25007 -2;25045 -2;25511 -2;25569 -2;25510 \
    -1;25568 -1;25598 -1;25617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04892 R001.0615;16764 R001.0575;16853 R001.0544;18270 R001.0576;18367 R001.0546;18270 R001.057\
    7;18367 R001.0548;22382 R001.0578;22469 R001.0550;21724 R001.0579;21747 R001.0552;22384 R001.0\
    580;22471 R001.0554;22384 R001.0581;22471 R001.0556;24423 R001.0582;24447 R001.0558;24581 R001\
    .0583;24617 R001.0560;25007 R001.0584;25045 R001.0562;25007 R001.0585;25045 R001.0564;25510 R0\
    01.0586;25568 R001.0566;25258 R001.0587;25298 R001.0568;25511 R001.0588;25569 R001.0570;25511 \
    R001.0589;25569 R001.0572;25598 R001.0590;25617 R001.0574"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04890 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-100491) 8388608, degreeTerms% "04890 1;0489\
    1 -1;24135 -1;24459 -1;24581 -2;24617 -2;24583 -2;24619 -2;25007 -4;25045 -4;25257 -1;2529\
    7 -1;25510 -2;25568 -2;25258 -1;25298 -1;25511 -2;25569 -2;25598 -1;25617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04891 P003.1074;24135 R001.0604;24459 R001.0619;24581 R001.0583;24617 R001.0560;24583 R001.059\
    6;24619 R001.0561;25007 R001.0584;25045 R001.0562;24583 R001.0605;24619 R001.0563;25007 R001.0\
    585;25045 R001.0564;25257 R001.0597;25297 R001.0565;25510 R001.0586;25568 R001.0566;24581 R001\
    .0602;24617 R001.0612;25258 R001.0587;25298 R001.0568;25007 R001.0617;25045 R001.0613;25511 R0\
    01.0588;25569 R001.0570;25007 R001.0618;25045 R001.0614;25511 R001.0589;25569 R001.0572;25510 \
    R001.0599;25568 R001.0573;25598 R001.0590;25617 R001.0574"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02501 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1046439) 67108864, degreeTerms% "02501 1;02504 \
    -1;04899 -1;07390 -2;07406 -2;10210 -4;12500 -1;13349 -2;12510 -1;13388 -2;14596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02504 P003.1073;04899 P003.1074;07390 P003.1075;07406 P003.1076;10210 P003.1077;07406 P003.107\
    8;10210 P003.1079;12500 P003.1080;13349 P003.1081;07390 P003.1082;12510 P003.1083;10210 P003.1\
    107;13388 P003.1085;10210 P003.1108;13388 P003.1087;13349 P003.1088;14596 R001.0621"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02501 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-529439) 67108864, degreeTerms% "02501 1;02502 -\
    1;06110 -1;07390 -1;09738 -2;10210 -2;12990 -1;13349 -1;12427 -1;12510 -1;13029 -2;13388 -2;14\
    535 -1;14596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02502 P003.1109;06110 P003.1090;07390 P003.1075;09738 P003.1091;10210 P003.1077;09738 P003.109\
    2;10210 P003.1079;12990 P003.1093;13349 P003.1081;12427 P003.1094;12510 P003.1083;13029 P003.1\
    095;13388 P003.1085;13029 P003.1096;13388 P003.1087;14535 R001.0622;14596 R001.0621"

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
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02501 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-305483) 67108864, degreeTerms% "02501 1;02503 -\
    1;06205 -1;07406 -1;09738 -2;10210 -2;12411 -1;12500 -1;12990 -2;13349 -2;13029 -1;13388 -1;14\
    535 -1;14596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02503 P003.1098;06205 P003.1099;07406 P003.1076;09738 P003.1091;10210 P003.1077;12411 P003.110\
    0;12500 P003.1080;12990 P003.1093;13349 P003.1081;09738 P003.1110;10210 P003.1107;13029 P003.1\
    095;13388 P003.1085;12990 P003.1102;13349 P003.1088;14535 R001.0622;14596 R001.0621"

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
noncomputable def row8 : WeightedRow := ⟨mkRat (-305483) 67108864, degreeTerms% "02501 1;02503 -\
    1;06205 -1;07406 -1;09738 -2;10210 -2;12411 -1;12500 -1;12990 -2;13349 -2;13029 -1;13388 -1;14\
    535 -1;14596 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02501 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-529439) 67108864, degreeTerms% "02501 1;02502 -\
    1;06110 -1;07390 -1;12427 -1;12510 -1;09738 -2;10210 -2;13029 -2;13388 -2;12990 -1;13349 -1;14\
    535 -1;14596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02502 P003.1109;06110 P003.1090;07390 P003.1075;09738 P003.1091;10210 P003.1077;09738 P003.109\
    2;10210 P003.1079;12990 P003.1093;13349 P003.1081;12427 P003.1094;12510 P003.1083;13029 P003.1\
    095;13388 P003.1085;13029 P003.1096;13388 P003.1087;14535 R001.0622;14596 R001.0621"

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
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04895 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-251025) 16777216, degreeTerms% "04895 1;04899 \
    -1;16212 -1;16855 -2;16858 -2;18372 -4;21748 -1;22476 -2;21750 -1;22482 -2;24453 -1;24460 -1;2\
    4623 -2;24626 -2;25053 -4;25307 -1;25583 -2;25309 -1;25585 -2;25618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04899 P003.1074;16212 R001.0543;16855 R001.0544;16858 R001.0545;18372 R001.0546;16858 R001.054\
    7;18372 R001.0548;21748 R001.0549;22476 R001.0550;16855 R001.0551;21750 R001.0552;18372 R001.0\
    610;22482 R001.0554;18372 R001.0611;22482 R001.0556;22476 R001.0557;24453 R001.0558;24460 R001\
    .0559;24623 R001.0560;24626 R001.0561;25053 R001.0562;24626 R001.0563;25053 R001.0564;25307 R0\
    01.0565;25583 R001.0566;24623 R001.0612;25309 R001.0568;25053 R001.0613;25585 R001.0570;25053 \
    R001.0614;25585 R001.0572;25583 R001.0573;25618 R001.0574"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04895 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (251505) 33554432, degreeTerms% "04895 1;04897 -\
    1;16767 -1;16855 -1;18275 -2;18372 -2;22389 -1;22476 -1;21729 -1;21750 -1;22395 -2;22482 -2;24\
    429 -1;24453 -1;24593 -1;24623 -1;25015 -2;25053 -2;25525 -1;25583 -1;25269 -1;25309 -1;25527 \
    -2;25585 -2;25599 -1;25618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04897 R001.0615;16767 R001.0575;16855 R001.0544;18275 R001.0576;18372 R001.0546;18275 R001.057\
    7;18372 R001.0548;22389 R001.0578;22476 R001.0550;21729 R001.0579;21750 R001.0552;22395 R001.0\
    580;22482 R001.0554;22395 R001.0581;22482 R001.0556;24429 R001.0582;24453 R001.0558;24593 R001\
    .0583;24623 R001.0560;25015 R001.0584;25053 R001.0562;25015 R001.0585;25053 R001.0564;25525 R0\
    01.0586;25583 R001.0566;25269 R001.0587;25309 R001.0568;25527 R001.0588;25585 R001.0570;25527 \
    R001.0589;25585 R001.0572;25599 R001.0590;25618 R001.0574"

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
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04895 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-47227) 16777216, degreeTerms% "04895 1;04898 -\
    1;16772 -1;16858 -1;18275 -2;18372 -2;21726 -1;21748 -1;22389 -2;22476 -2;22395 -1;22482 -1;24\
    429 -1;24453 -1;24598 -1;24626 -1;25015 -2;25053 -2;25267 -1;25307 -1;25525 -2;25583 -2;25527 \
    -1;25585 -1;25599 -1;25618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04898 R001.0591;16772 R001.0592;16858 R001.0545;18275 R001.0576;18372 R001.0546;21726 R001.059\
    3;21748 R001.0549;22389 R001.0578;22476 R001.0550;18275 R001.0616;18372 R001.0610;22395 R001.0\
    580;22482 R001.0554;22389 R001.0595;22476 R001.0557;24429 R001.0582;24453 R001.0558;24598 R001\
    .0596;24626 R001.0561;25015 R001.0584;25053 R001.0562;25267 R001.0597;25307 R001.0565;25525 R0\
    01.0586;25583 R001.0566;25015 R001.0617;25053 R001.0613;25527 R001.0588;25585 R001.0570;25525 \
    R001.0599;25583 R001.0573;25599 R001.0590;25618 R001.0574"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-47227) 16777216, degreeTerms% "04895 1;04898 -\
    1;16772 -1;16858 -1;18275 -2;18372 -2;21726 -1;21748 -1;22389 -2;22476 -2;22395 -1;22482 -1;24\
    429 -1;24453 -1;24598 -1;24626 -1;25015 -2;25053 -2;25267 -1;25307 -1;25525 -2;25583 -2;25527 \
    -1;25585 -1;25599 -1;25618 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04895 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (251505) 33554432, degreeTerms% "04895 1;04897 -\
    1;16767 -1;16855 -1;21729 -1;21750 -1;18275 -2;18372 -2;22395 -2;22482 -2;22389 -1;22476 -1;24\
    429 -1;24453 -1;24593 -1;24623 -1;25269 -1;25309 -1;25015 -2;25053 -2;25527 -2;25585 -2;25525 \
    -1;25583 -1;25599 -1;25618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04897 R001.0615;16767 R001.0575;16855 R001.0544;18275 R001.0576;18372 R001.0546;18275 R001.057\
    7;18372 R001.0548;22389 R001.0578;22476 R001.0550;21729 R001.0579;21750 R001.0552;22395 R001.0\
    580;22482 R001.0554;22395 R001.0581;22482 R001.0556;24429 R001.0582;24453 R001.0558;24593 R001\
    .0583;24623 R001.0560;25015 R001.0584;25053 R001.0562;25015 R001.0585;25053 R001.0564;25525 R0\
    01.0586;25583 R001.0566;25269 R001.0587;25309 R001.0568;25527 R001.0588;25585 R001.0570;25527 \
    R001.0589;25585 R001.0572;25599 R001.0590;25618 R001.0574"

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
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04895 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1140561) 67108864, degreeTerms% "04895 1;0\
    4896 -1;24144 -1;24460 -1;24593 -2;24623 -2;24598 -2;24626 -2;25015 -4;25053 -4;25267 -1;2\
    5307 -1;25525 -2;25583 -2;25269 -1;25309 -1;25527 -2;25585 -2;25599 -1;25618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04896 P003.1074;24144 R001.0604;24460 R001.0559;24593 R001.0583;24623 R001.0560;24598 R001.059\
    6;24626 R001.0561;25015 R001.0584;25053 R001.0562;24598 R001.0605;24626 R001.0563;25015 R001.0\
    585;25053 R001.0564;25267 R001.0597;25307 R001.0565;25525 R001.0586;25583 R001.0566;24593 R001\
    .0602;24623 R001.0612;25269 R001.0587;25309 R001.0568;25015 R001.0617;25053 R001.0613;25527 R0\
    01.0588;25585 R001.0570;25015 R001.0618;25053 R001.0614;25527 R001.0589;25585 R001.0572;25525 \
    R001.0599;25583 R001.0573;25599 R001.0590;25618 R001.0574"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04384


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02510 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-494945) 67108864, degreeTerms% "02510 1;02512 -\
    1;04903 -1;07401 -4;10215 -4;12505 -2;13362 -4;14599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02512 P003.1073;04903 P003.1074;07401 P003.1075;07401 P003.1076;10215 P003.1077;07401 P003.107\
    8;10215 P003.1079;12505 P003.1080;13362 P003.1081;07401 P003.1082;12505 P003.1083;10215 P003.1\
    084;13362 P003.1085;10215 P003.1086;13362 P003.1087;13362 P003.1088;14599 R001.0621"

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
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02510 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-354287) 33554432, degreeTerms% "02510 1;02511 -\
    1;06135 -1;07401 -1;09743 -2;10215 -2;13003 -3;13362 -3;12416 -1;12505 -1;14538 -1;14599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02511 P003.1109;06135 P003.1090;07401 P003.1075;09743 P003.1091;10215 P003.1077;09743 P003.109\
    2;10215 P003.1079;13003 P003.1093;13362 P003.1081;12416 P003.1094;12505 P003.1083;13003 P003.1\
    095;13362 P003.1085;13003 P003.1096;13362 P003.1087;14538 R001.0622;14599 R001.0621"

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
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02510 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-354287) 33554432, degreeTerms% "02510 1;02511 -\
    1;06135 -1;07401 -1;09743 -2;10215 -2;12416 -1;12505 -1;13003 -3;13362 -3;14538 -1;14599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02511 P003.1109;06135 P003.1090;07401 P003.1075;09743 P003.1091;10215 P003.1077;09743 P003.109\
    2;10215 P003.1079;13003 P003.1093;13362 P003.1081;12416 P003.1094;12505 P003.1083;13003 P003.1\
    095;13362 P003.1085;13003 P003.1096;13362 P003.1087;14538 R001.0622;14599 R001.0621"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-354287) 33554432, degreeTerms% "02510 1;02511 -\
    1;06135 -1;07401 -1;09743 -2;10215 -2;12416 -1;12505 -1;13003 -3;13362 -3;14538 -1;14599 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02510 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-354287) 33554432, degreeTerms% "02510 1;02511 -\
    1;06135 -1;07401 -1;12416 -1;12505 -1;09743 -2;10215 -2;13003 -3;13362 -3;14538 -1;14599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02511 P003.1109;06135 P003.1090;07401 P003.1075;09743 P003.1091;10215 P003.1077;09743 P003.109\
    2;10215 P003.1079;13003 P003.1093;13362 P003.1081;12416 P003.1094;12505 P003.1083;13003 P003.1\
    095;13362 P003.1085;13003 P003.1096;13362 P003.1087;14538 R001.0622;14599 R001.0621"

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
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04900 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-228513) 67108864, degreeTerms% "04900 1;04903 -\
    1;16213 -1;16857 -4;18373 -4;21749 -2;22478 -4;24454 -1;24461 -1;24625 -4;25054 -4;25308 -2;25\
    584 -4;25619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04903 P003.1074;16213 R001.0543;16857 R001.0544;16857 R001.0545;18373 R001.0546;16857 R001.054\
    7;18373 R001.0548;21749 R001.0549;22478 R001.0550;16857 R001.0551;21749 R001.0552;18373 R001.0\
    553;22478 R001.0554;18373 R001.0555;22478 R001.0556;22478 R001.0557;24454 R001.0558;24461 R001\
    .0606;24625 R001.0560;24625 R001.0561;25054 R001.0562;24625 R001.0563;25054 R001.0564;25308 R0\
    01.0565;25584 R001.0566;24625 R001.0612;25308 R001.0568;25054 R001.0569;25584 R001.0570;25054 \
    R001.0571;25584 R001.0572;25584 R001.0573;25619 R001.0574"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04900 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-256049) 67108864, degreeTerms% "04900 1;04902 -\
    1;16769 -1;16857 -1;18276 -2;18373 -2;22391 -3;22478 -3;21727 -1;21749 -1;24430 -1;24454 -1;24\
    595 -1;24625 -1;25016 -2;25054 -2;25526 -3;25584 -3;25268 -1;25308 -1;25600 -1;25619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04902 R001.0615;16769 R001.0575;16857 R001.0544;18276 R001.0576;18373 R001.0546;18276 R001.057\
    7;18373 R001.0548;22391 R001.0578;22478 R001.0550;21727 R001.0579;21749 R001.0552;22391 R001.0\
    580;22478 R001.0554;22391 R001.0581;22478 R001.0556;24430 R001.0582;24454 R001.0558;24595 R001\
    .0583;24625 R001.0560;25016 R001.0584;25054 R001.0562;25016 R001.0585;25054 R001.0564;25526 R0\
    01.0586;25584 R001.0566;25268 R001.0587;25308 R001.0568;25526 R001.0588;25584 R001.0570;25526 \
    R001.0589;25584 R001.0572;25600 R001.0590;25619 R001.0574"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04900 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-256049) 67108864, degreeTerms% "04900 1;04902 -\
    1;16769 -1;16857 -1;18276 -2;18373 -2;21727 -1;21749 -1;22391 -3;22478 -3;24430 -1;24454 -1;24\
    595 -1;24625 -1;25016 -2;25054 -2;25268 -1;25308 -1;25526 -3;25584 -3;25600 -1;25619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04902 R001.0615;16769 R001.0575;16857 R001.0544;18276 R001.0576;18373 R001.0546;18276 R001.057\
    7;18373 R001.0548;22391 R001.0578;22478 R001.0550;21727 R001.0579;21749 R001.0552;22391 R001.0\
    580;22478 R001.0554;22391 R001.0581;22478 R001.0556;24430 R001.0582;24454 R001.0558;24595 R001\
    .0583;24625 R001.0560;25016 R001.0584;25054 R001.0562;25016 R001.0585;25054 R001.0564;25526 R0\
    01.0586;25584 R001.0566;25268 R001.0587;25308 R001.0568;25526 R001.0588;25584 R001.0570;25526 \
    R001.0589;25584 R001.0572;25600 R001.0590;25619 R001.0574"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-256049) 67108864, degreeTerms% "04900 1;04902 -\
    1;16769 -1;16857 -1;18276 -2;18373 -2;21727 -1;21749 -1;22391 -3;22478 -3;24430 -1;24454 -1;24\
    595 -1;24625 -1;25016 -2;25054 -2;25268 -1;25308 -1;25526 -3;25584 -3;25600 -1;25619 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04900 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-256049) 67108864, degreeTerms% "04900 1;04902 -\
    1;16769 -1;16857 -1;21727 -1;21749 -1;18276 -2;18373 -2;22391 -3;22478 -3;24430 -1;24454 -1;24\
    595 -1;24625 -1;25268 -1;25308 -1;25016 -2;25054 -2;25526 -3;25584 -3;25600 -1;25619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04902 R001.0615;16769 R001.0575;16857 R001.0544;18276 R001.0576;18373 R001.0546;18276 R001.057\
    7;18373 R001.0548;22391 R001.0578;22478 R001.0550;21727 R001.0579;21749 R001.0552;22391 R001.0\
    580;22478 R001.0554;22391 R001.0581;22478 R001.0556;24430 R001.0582;24454 R001.0558;24595 R001\
    .0583;24625 R001.0560;25016 R001.0584;25054 R001.0562;25016 R001.0585;25054 R001.0564;25526 R0\
    01.0586;25584 R001.0566;25268 R001.0587;25308 R001.0568;25526 R001.0588;25584 R001.0570;25526 \
    R001.0589;25584 R001.0572;25600 R001.0590;25619 R001.0574"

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
  DegreeReuse.fromVerified 4 ⟨671, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04900 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (186213) 67108864, degreeTerms% "04900 1;04901 -\
    1;24145 -1;24461 -1;24595 -4;24625 -4;25016 -4;25054 -4;25268 -2;25308 -2;25526 -4;25584 -4;25\
    600 -1;25619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04901 P003.1074;24145 R001.0604;24461 R001.0606;24595 R001.0583;24625 R001.0560;24595 R001.059\
    6;24625 R001.0561;25016 R001.0584;25054 R001.0562;24595 R001.0605;24625 R001.0563;25016 R001.0\
    585;25054 R001.0564;25268 R001.0597;25308 R001.0565;25526 R001.0586;25584 R001.0566;24595 R001\
    .0602;24625 R001.0612;25268 R001.0587;25308 R001.0568;25016 R001.0598;25054 R001.0569;25526 R0\
    01.0588;25584 R001.0570;25016 R001.0603;25054 R001.0571;25526 R001.0589;25584 R001.0572;25526 \
    R001.0599;25584 R001.0573;25600 R001.0590;25619 R001.0574"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00085 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-197953) 67108864, degreeTerms% "00085 1;00088 \
    -1;00297 -1;00538 -1;00603 -1;00691 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00088 P001.0603;00297 P001.0481;00538 P001.0604;00603 P001.0482;00691 P001.0602"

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
noncomputable def row12 : WeightedRow := ⟨mkRat (-197953) 67108864, degreeTerms% "00085 1;00088 \
    -1;00297 -1;00538 -1;00603 -1;00691 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00085 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1485825) 67108864, degreeTerms% "00085 1;0008\
    6 -1;00465 -1;00603 -2;00691 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00086 P001.0443;00465 P001.0483;00603 P001.0482;00603 P001.0479;00691 P001.0602"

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
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00456 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-71957) 33554432, degreeTerms% "00456 1;00458 -\
    1;01180 -1;02212 -1;01670 -1;02398 -1;02733 -1;03268 -1;03066 -1;03514 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00458 P001.0571;01180 P001.0531;01670 P001.0524;02212 P001.0532;02398 P001.0526;02733 P001.053\
    3;03066 P001.0528;03268 P001.0534;03514 P001.0530"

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

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-71957) 33554432, degreeTerms% "00456 1;00458 -\
    1;01180 -1;02212 -1;01670 -1;02398 -1;02733 -1;03268 -1;03066 -1;03514 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04400


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00456 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-42607) 8388608, degreeTerms% "00456 1;00465 -1;\
    00992 -1;01670 -2;02398 -1;02500 -1;03066 -2;03514 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00465 P001.0481;00992 P001.0523;01670 P001.0524;01670 P001.0525;02398 P001.0526;02500 P001.052\
    7;03066 P001.0528;03066 P001.0570;03514 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00456 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1553325) 67108864, degreeTerms% "00456 1;00457 \
    -1;02018 -1;02733 -2;03268 -1;02500 -1;03066 -2;03514 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00457 P001.0481;02018 P001.0537;02500 P001.0527;02733 P001.0533;03066 P001.0528;02733 P001.058\
    1;03066 P001.0570;03268 P001.0534;03514 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00282 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1166475) 67108864, degreeTerms% "00282 1;00287 \
    -1;01117 -1;01455 -1;02041 -1;02285 -1;02560 -1;02796 -1;03097 -1;03343 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00287 P001.0481;01117 P001.0572;01455 P002.0684;02041 P001.0532;02285 P002.0685;02560 P001.057\
    3;02796 P001.0528;03097 P001.0534;03343 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00282 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2565) 131072, degreeTerms% "00282 1;00297 -1;00\
    885 -1;01455 -1;01533 -1;02285 -1;02428 -1;02796 -1;02932 -1;03343 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00297 P001.0481;00885 P001.0523;01455 P002.0684;01533 P001.0525;02285 P002.0685;02428 P001.052\
    7;02796 P001.0528;02932 P001.0529;03343 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00282 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (228621) 67108864, degreeTerms% "00282 1;0028\
    4 -1;01175 -1;02041 -1;01533 -1;02285 -1;02728 -1;03097 -1;02932 -1;03343 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00284 P001.0481;01175 P001.0535;01533 P001.0525;02041 P001.0532;02285 P002.0685;02728 P001.053\
    6;02932 P001.0529;03097 P001.0534;03343 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00282 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (906081) 67108864, degreeTerms% "00282 1;0028\
    3 -1;01962 -1;02560 -1;02428 -1;02796 -1;02728 -1;03097 -1;02932 -1;03343 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00283 P001.0481;01962 P001.0537;02428 P001.0527;02560 P001.0573;02796 P001.0528;02728 P001.053\
    6;02932 P001.0529;03097 P001.0534;03343 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01168 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-254715) 33554432, degreeTerms% "01168 1;01171 -\
    1;04908 -1;05266 -1;05371 -1;05909 -1;08232 -1;08395 -1;08715 -1;08973 -1;08299 -1;08841 -1;08\
    441 -1;09051 -1;10376 -1;10659 -1;10708 -1;10894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01171 P002.0680;04908 P002.0688;05266 P002.0654;05371 P002.0669;05909 P002.0655;08232 P002.068\
    9;08395 P002.0658;08715 P002.0671;08973 P002.0659;08299 P002.0672;08841 P002.0662;08441 P002.0\
    673;09051 P002.0663;10376 P002.0674;10659 P002.0666;10708 P002.0675;10894 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01168 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1537053) 67108864, degreeTerms% "01168 1;01180 \
    -1;04001 -1;05266 -1;04276 -1;05909 -1;05583 -1;08395 -1;06510 -1;08973 -1;06191 -1;08841 -1;0\
    6636 -1;09051 -1;09668 -1;10659 -1;10249 -1;10894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01180 P002.0680;04001 P002.0652;04276 P002.0653;05266 P002.0654;05909 P002.0655;05583 P002.065\
    6;06510 P002.0657;08395 P002.0658;08973 P002.0659;06191 P002.0660;06636 P002.0661;08841 P002.0\
    662;09051 P002.0663;09668 P002.0686;10249 P002.0687;10659 P002.0666;10894 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01168 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-291337) 67108864, degreeTerms% "01168 1;01175 -\
    1;04053 -1;05371 -1;04276 -1;05909 -1;06108 -1;08715 -1;06510 -1;08973 -1;05667 -1;08441 -1;06\
    636 -1;09051 -1;09733 -1;10708 -1;10249 -1;10894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01175 P002.0680;04053 P002.0681;04276 P002.0653;05371 P002.0669;05909 P002.0655;06108 P002.067\
    7;06510 P002.0657;08715 P002.0671;08973 P002.0659;05667 P002.0682;06636 P002.0661;08441 P002.0\
    673;09051 P002.0663;09733 P002.0679;10249 P002.0687;10708 P002.0675;10894 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01168 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-139129) 67108864, degreeTerms% "01168 1;01170 -\
    1;05111 -1;08232 -1;05583 -1;08395 -1;06108 -1;08715 -1;06510 -1;08973 -1;09575 -1;10376 -1;09\
    668 -1;10659 -1;09733 -1;10708 -1;10249 -1;10894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01170 P002.0680;05111 P002.0676;05583 P002.0656;06108 P002.0677;06510 P002.0657;08232 P002.068\
    9;08395 P002.0658;08715 P002.0671;08973 P002.0659;09575 P002.0678;09668 P002.0686;09733 P002.0\
    679;10249 P002.0687;10376 P002.0674;10659 P002.0666;10708 P002.0675;10894 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01168 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (48829) 33554432, degreeTerms% "01168 1;0116\
    9 -1;05209 -1;08299 -1;06191 -1;08841 -1;05667 -1;08441 -1;06636 -1;09051 -1;09575 -1;1037\
    6 -1;09668 -1;10659 -1;09733 -1;10708 -1;10249 -1;10894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01169 P002.0680;05209 P002.0683;06191 P002.0660;05667 P002.0682;06636 P002.0661;08299 P002.067\
    2;08841 P002.0662;08441 P002.0673;09051 P002.0663;09575 P002.0678;09668 P002.0686;09733 P002.0\
    679;10249 P002.0687;10376 P002.0674;10659 P002.0666;10708 P002.0675;10894 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01111 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (124837) 67108864, degreeTerms% "01111 1;01117 -\
    1;03970 -1;04257 -1;05217 -1;05886 -1;05492 -1;06405 -2;08340 -1;08911 -2;06071 -1;08659 -1;09\
    613 -1;10217 -1;10624 -1;10874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01117 P002.0651;03970 P002.0652;04257 R001.0623;05217 P002.0654;05886 R001.0624;05492 P002.065\
    6;06405 P002.0657;08340 P002.0658;08911 P002.0659;06071 P002.0660;06405 P002.0661;08659 P002.0\
    662;08911 P002.0663;09613 P002.0664;10217 P002.0665;10624 P002.0666;10874 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01111 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (124837) 67108864, degreeTerms% "01111 1;01117 -\
    1;03970 -1;04257 -1;05217 -1;05886 -1;06071 -1;06405 -2;08659 -1;08911 -2;05492 -1;08340 -1;09\
    613 -1;10217 -1;10624 -1;10874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01117 P002.0651;03970 P002.0652;04257 R001.0623;05217 P002.0654;05886 R001.0624;05492 P002.065\
    6;06405 P002.0657;08340 P002.0658;08911 P002.0659;06071 P002.0660;06405 P002.0661;08659 P002.0\
    662;08911 P002.0663;09613 P002.0664;10217 P002.0665;10624 P002.0666;10874 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01111 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-708315) 67108864, degreeTerms% "01111 1;01113 \
    -1;04907 -1;05217 -2;05886 -1;08230 -2;08340 -2;08659 -2;08911 -2;10356 -1;10624 -2;10874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01113 P002.0651;04907 P002.0668;05217 P002.0654;05217 P002.0669;05886 R001.0624;08230 P002.067\
    0;08340 P002.0658;08659 P002.0671;08911 P002.0659;08230 P002.0672;08659 P002.0662;08340 P002.0\
    673;08911 P002.0663;10356 P002.0674;10624 P002.0666;10624 P002.0675;10874 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01111 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-128399) 33554432, degreeTerms% "01111 1;01112 \
    -1;05069 -1;05492 -1;06071 -1;06405 -1;08230 -1;08340 -1;08659 -1;08911 -1;09509 -1;09613 -2;1\
    0217 -1;10356 -1;10624 -2;10874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01112 P002.0651;05069 P002.0676;05492 P002.0656;06071 P002.0677;06405 P002.0657;08230 P002.067\
    0;08340 P002.0658;08659 P002.0671;08911 P002.0659;09509 P002.0678;09613 P002.0664;09613 P002.0\
    679;10217 P002.0665;10356 P002.0674;10624 P002.0666;10624 P002.0675;10874 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01111 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-128399) 33554432, degreeTerms% "01111 1;01112 \
    -1;05069 -1;06071 -1;05492 -1;06405 -1;08230 -1;08659 -1;08340 -1;08911 -1;09509 -1;09613 -2;1\
    0217 -1;10356 -1;10624 -2;10874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01112 P002.0651;05069 P002.0676;05492 P002.0656;06071 P002.0677;06405 P002.0657;08230 P002.067\
    0;08340 P002.0658;08659 P002.0671;08911 P002.0659;09509 P002.0678;09613 P002.0664;09613 P002.0\
    679;10217 P002.0665;10356 P002.0674;10624 P002.0666;10624 P002.0675;10874 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04400
end
end

/- ENReplay.Batches.Degree.B0069 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04416


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04904 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-89367) 33554432, degreeTerms% "04904 1;0490\
    8 -1;16230 -1;16875 -1;16880 -1;18374 -1;18083 -1;18842 -1;21858 -1;22500 -1;18091 -1;2186\
    7 -2;18846 -1;22505 -2;25647 -1;25793 -2;25802 -1;26466 -2;21771 -1;21888 -1;25738 -1;2642\
    8 -1;25777 -1;26455 -1;25832 -1;26493 -1;27323 -1;27361 -1;27365 -1;27388 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04908 R001.0625;16230 R001.0626;16875 R001.0627;16880 R001.0628;18374 R001.0629;18083 R001.063\
    0;18842 R001.0631;21858 R001.0632;22500 R001.0633;18091 R001.0634;21867 R001.0635;18846 R001.0\
    636;22505 R001.0637;25647 R001.0638;25793 R001.0639;25802 R002.0640;26466 R002.0641;21771 R002\
    .0642;21867 R002.0643;21888 R002.0644;22505 R002.0645;25738 R002.0646;25793 R002.0647;26428 R0\
    02.0648;26466 R002.0649;25777 R002.0650;26455 R002.0651;25832 R002.0652;26493 R002.0653;27323 \
    R002.0654;27361 R002.0655;27365 R002.0656;27388 R002.0657"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04904 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-89367) 33554432, degreeTerms% "04904 1;0490\
    8 -1;16230 -1;16875 -1;16880 -1;18374 -1;18083 -1;18842 -1;21858 -1;22500 -1;21771 -1;2186\
    7 -2;21888 -1;22505 -2;25738 -1;25793 -2;26428 -1;26466 -2;18091 -1;18846 -1;25647 -1;2580\
    2 -1;25777 -1;26455 -1;25832 -1;26493 -1;27323 -1;27361 -1;27365 -1;27388 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04908 R001.0625;16230 R001.0626;16875 R001.0627;16880 R001.0628;18374 R001.0629;18083 R001.063\
    0;18842 R001.0631;21858 R001.0632;22500 R001.0633;18091 R001.0634;21867 R001.0635;18846 R001.0\
    636;22505 R001.0637;25647 R001.0638;25793 R001.0639;25802 R002.0640;26466 R002.0641;21771 R002\
    .0642;21867 R002.0643;21888 R002.0644;22505 R002.0645;25738 R002.0646;25793 R002.0647;26428 R0\
    02.0648;26466 R002.0649;25777 R002.0650;26455 R002.0651;25832 R002.0652;26493 R002.0653;27323 \
    R002.0654;27361 R002.0655;27365 R002.0656;27388 R002.0657"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04904 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-45685) 33554432, degreeTerms% "04904 1;0490\
    7 -1;16240 -1;16880 -2;18374 -1;21766 -1;21858 -2;22500 -1;18109 -2;18846 -2;21888 -2;2250\
    5 -2;25747 -2;25802 -2;26428 -2;26466 -2;25664 -1;25832 -2;26493 -1;27332 -1;27365 -2;2738\
    8 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04907 R002.0658;16240 R002.0659;16880 R001.0628;16880 R002.0660;18374 R001.0629;21766 R002.066\
    1;21858 R001.0632;21858 R002.0662;22500 R001.0633;18109 R002.0663;18846 R001.0636;21888 R002.0\
    664;22505 R001.0637;25747 R002.0665;25802 R002.0640;26428 R002.0666;26466 R002.0641;18109 R002\
    .0667;21888 R002.0644;18846 R002.0668;22505 R002.0645;25747 R002.0669;26428 R002.0648;25802 R0\
    02.0670;26466 R002.0649;25664 R002.0671;25832 R002.0652;25832 R002.0672;26493 R002.0653;27332 \
    R002.0673;27365 R002.0656;27365 R002.0674;27388 R002.0657"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04904 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (229503) 16777216, degreeTerms% "04904 1;0490\
    6 -1;17924 -1;18083 -2;18842 -1;21766 -1;21858 -2;22500 -1;25620 -2;25647 -2;25738 -2;2579\
    3 -2;25747 -2;25802 -2;26428 -2;26466 -2;27296 -1;27323 -2;27361 -1;27332 -1;27365 -2;2738\
    8 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04906 R002.0658;17924 R002.0675;18083 R001.0630;18083 R002.0676;18842 R001.0631;21766 R002.066\
    1;21858 R001.0632;21858 R002.0662;22500 R001.0633;25620 R002.0677;25647 R001.0638;25738 R002.0\
    678;25793 R001.0639;25747 R002.0665;25802 R002.0640;26428 R002.0666;26466 R002.0641;25620 R002\
    .0679;25738 R002.0646;25647 R002.0680;25793 R002.0647;25747 R002.0669;26428 R002.0648;25802 R0\
    02.0670;26466 R002.0649;27296 R002.0681;27323 R002.0654;27323 R002.0682;27361 R002.0655;27332 \
    R002.0673;27365 R002.0656;27365 R002.0674;27388 R002.0657"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04904 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (246153) 33554432, degreeTerms% "04904 1;0490\
    5 -1;17929 -1;18091 -1;21771 -1;21867 -1;18109 -1;18846 -1;21888 -1;22505 -1;25620 -1;2564\
    7 -1;25738 -1;25793 -1;25747 -1;25802 -1;26428 -1;26466 -1;25637 -1;25777 -2;26455 -1;2566\
    4 -1;25832 -2;26493 -1;27296 -1;27323 -2;27361 -1;27332 -1;27365 -2;27388 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04905 R001.0625;17929 R002.0683;18091 R001.0634;21771 R002.0684;21867 R001.0635;18109 R002.066\
    3;18846 R001.0636;21888 R002.0664;22505 R001.0637;25620 R002.0677;25647 R001.0638;25738 R002.0\
    678;25793 R001.0639;25747 R002.0665;25802 R002.0640;26428 R002.0666;26466 R002.0641;25637 R002\
    .0685;25777 R002.0650;25777 R002.0686;26455 R002.0651;25664 R002.0671;25832 R002.0652;25832 R0\
    02.0672;26493 R002.0653;27296 R002.0681;27323 R002.0654;27323 R002.0682;27361 R002.0655;27332 \
    R002.0673;27365 R002.0656;27365 R002.0674;27388 R002.0657"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04904 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (246153) 33554432, degreeTerms% "04904 1;0490\
    5 -1;17929 -1;21771 -1;18091 -1;21867 -1;18109 -1;21888 -1;18846 -1;22505 -1;25620 -1;2573\
    8 -1;25647 -1;25793 -1;25747 -1;26428 -1;25802 -1;26466 -1;25637 -1;25777 -2;26455 -1;2566\
    4 -1;25832 -2;26493 -1;27296 -1;27323 -2;27361 -1;27332 -1;27365 -2;27388 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04905 R001.0625;17929 R002.0683;18091 R001.0634;21771 R002.0684;21867 R001.0635;18109 R002.066\
    3;18846 R001.0636;21888 R002.0664;22505 R001.0637;25620 R002.0677;25647 R001.0638;25738 R002.0\
    678;25793 R001.0639;25747 R002.0665;25802 R002.0640;26428 R002.0666;26466 R002.0641;25637 R002\
    .0685;25777 R002.0650;25777 R002.0686;26455 R002.0651;25664 R002.0671;25832 R002.0652;25832 R0\
    02.0672;26493 R002.0653;27296 R002.0681;27323 R002.0654;27323 R002.0682;27361 R002.0655;27332 \
    R002.0673;27365 R002.0656;27365 R002.0674;27388 R002.0657"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00104 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3913337) 67108864, degreeTerms% "00104 1;00109 \
    -1;00323 -1;00568 -2;00712 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00109 P001.0443;00323 P001.0481;00568 P001.0478;00568 P001.0482;00712 P001.0480"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00104 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (331385) 33554432, degreeTerms% "00104 1;0010\
    5 -1;00391 -1;00568 -1;00656 -1;00712 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00105 P001.0569;00391 P001.0477;00568 P001.0478;00656 P001.0479;00712 P001.0480"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (331385) 33554432, degreeTerms% "00104 1;0010\
    5 -1;00391 -1;00568 -1;00656 -1;00712 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00376 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1463797) 67108864, degreeTerms% "00376 1;00381 \
    -1;01138 -1;02099 -1;01512 -1;02337 -1;02602 -1;03205 -1;02893 -1;03451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00381 P001.0481;01138 P001.0531;01512 P001.0524;02099 P001.0532;02337 P001.0526;02602 P001.053\
    3;02893 P001.0528;03205 P001.0534;03451 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00376 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1578877) 33554432, degreeTerms% "00376 1;0037\
    8 -1;01214 -1;02099 -1;01591 -1;02337 -1;02746 -1;03205 -1;03008 -1;03451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00378 P001.0481;01214 P001.0535;01591 P001.0525;02099 P001.0532;02337 P001.0526;02746 P001.053\
    6;03008 P001.0529;03205 P001.0534;03451 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00376 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1147429) 33554432, degreeTerms% "00376 1;0039\
    1 -1;00934 -1;01512 -1;01591 -1;02337 -1;02469 -1;02893 -1;03008 -1;03451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00391 P001.0481;00934 P001.0523;01512 P001.0524;01591 P001.0525;02337 P001.0526;02469 P001.052\
    7;02893 P001.0528;03008 P001.0529;03451 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00376 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2408851) 67108864, degreeTerms% "00376 1;0037\
    7 -1;01999 -1;02602 -1;02746 -1;03205 -1;02469 -1;02893 -1;03008 -1;03451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00377 P001.0481;01999 P001.0537;02469 P001.0527;02602 P001.0533;02893 P001.0528;02746 P001.053\
    6;03008 P001.0529;03205 P001.0534;03451 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01208 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2796823) 67108864, degreeTerms% "01208 1;0121\
    0 -1;04913 -1;05287 -2;05928 -1;08251 -2;08407 -2;08736 -2;08991 -2;10389 -1;10673 -2;10907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01210 P002.0651;04913 P002.0690;05287 P002.0654;05287 P002.0669;05928 P002.0655;08251 P002.068\
    9;08407 P002.0658;08736 P002.0671;08991 P002.0659;08251 P002.0691;08736 P002.0662;08407 P002.0\
    673;08991 P002.0663;10389 P002.0674;10673 P002.0666;10673 P002.0675;10907 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01208 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (997501) 67108864, degreeTerms% "01208 1;01214 -\
    1;04014 -1;05287 -1;04295 -1;05928 -1;05604 -1;08407 -1;06538 -2;08991 -2;06127 -1;08736 -1;09\
    701 -1;10673 -1;10273 -1;10907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01214 P002.0651;04014 P002.0652;04295 P002.0653;05287 P002.0654;05928 P002.0655;05604 P002.065\
    6;06538 P002.0657;08407 P002.0658;08991 P002.0659;06127 P002.0660;06538 P002.0661;08736 P002.0\
    662;08991 P002.0663;09701 P002.0686;10273 P002.0687;10673 P002.0666;10907 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01208 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (997501) 67108864, degreeTerms% "01208 1;01214 -\
    1;04014 -1;05287 -1;04295 -1;05928 -1;06127 -1;08736 -1;06538 -2;08991 -2;05604 -1;08407 -1;09\
    701 -1;10673 -1;10273 -1;10907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01214 P002.0651;04014 P002.0652;04295 P002.0653;05287 P002.0654;05928 P002.0655;05604 P002.065\
    6;06538 P002.0657;08407 P002.0658;08991 P002.0659;06127 P002.0660;06538 P002.0661;08736 P002.0\
    662;08991 P002.0663;09701 P002.0686;10273 P002.0687;10673 P002.0666;10907 P002.0667"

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

end EN.Certificate.ReplayDegreeRows.Rows04416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04432


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01208 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (252247) 67108864, degreeTerms% "01208 1;0120\
    9 -1;05139 -1;08251 -1;05604 -1;08407 -1;06127 -1;08736 -1;06538 -1;08991 -1;09582 -1;1038\
    9 -1;09701 -2;10673 -2;10273 -1;10907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01209 P002.0651;05139 P002.0676;05604 P002.0656;06127 P002.0677;06538 P002.0657;08251 P002.068\
    9;08407 P002.0658;08736 P002.0671;08991 P002.0659;09582 P002.0678;09701 P002.0686;09701 P002.0\
    692;10273 P002.0687;10389 P002.0674;10673 P002.0666;10673 P002.0675;10907 P002.0667"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01208 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (252247) 67108864, degreeTerms% "01208 1;0120\
    9 -1;05139 -1;08251 -1;06127 -1;08736 -1;05604 -1;08407 -1;06538 -1;08991 -1;09582 -1;1038\
    9 -1;09701 -2;10673 -2;10273 -1;10907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01209 P002.0651;05139 P002.0676;05604 P002.0656;06127 P002.0677;06538 P002.0657;08251 P002.068\
    9;08407 P002.0658;08736 P002.0671;08991 P002.0659;09582 P002.0678;09701 P002.0686;09701 P002.0\
    692;10273 P002.0687;10389 P002.0674;10673 P002.0666;10673 P002.0675;10907 P002.0667"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00314 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-759121) 33554432, degreeTerms% "00314 1;00323 -\
    1;00899 -1;01475 -2;02302 -1;02456 -1;02851 -2;03362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00323 P001.0481;00899 P001.0523;01475 P001.0524;01475 P001.0525;02302 P001.0526;02456 P001.052\
    7;02851 P001.0528;02851 P001.0570;03362 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00314 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (10219) 262144, degreeTerms% "00314 1;00316 -1;01\
    133 -1;01475 -1;02059 -1;02302 -1;02597 -1;02851 -1;03116 -1;03362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00316 P001.0571;01133 P001.0572;01475 P001.0524;02059 P001.0532;02302 P001.0526;02597 P001.057\
    3;02851 P001.0528;03116 P001.0534;03362 P001.0530"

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
noncomputable def row4 : WeightedRow := ⟨mkRat (10219) 262144, degreeTerms% "00314 1;00316 -1;01\
    133 -1;01475 -1;02059 -1;02302 -1;02597 -1;02851 -1;03116 -1;03362 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00314 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-6351721) 33554432, degreeTerms% "00314 1;00315 \
    -1;01981 -1;02456 -1;02597 -2;02851 -2;03116 -1;03362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00315 P001.0481;01981 P001.0537;02456 P001.0527;02597 P001.0573;02851 P001.0528;02597 P001.053\
    6;02851 P001.0570;03116 P001.0534;03362 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01126 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-688859) 67108864, degreeTerms% "01126 1;01138 -\
    1;03976 -1;05224 -1;04263 -1;05892 -1;05506 -1;08353 -1;06419 -1;08924 -1;06096 -1;08687 -1;06\
    447 -1;08945 -1;09632 -1;10631 -1;10234 -1;10880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01138 P002.0680;03976 P002.0652;04263 P002.0653;05224 P002.0654;05892 P002.0655;05506 P002.065\
    6;06419 P002.0657;08353 P002.0658;08924 P002.0659;06096 P002.0660;06447 P002.0661;08687 P002.0\
    662;08945 P002.0663;09632 P002.0664;10234 P002.0665;10631 P002.0666;10880 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01126 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-408479) 8388608, degreeTerms% "01126 1;0112\
    9 -1;04912 -1;05224 -1;05245 -1;05892 -1;08237 -1;08353 -1;08666 -1;08924 -1;08249 -1;0868\
    7 -1;08367 -1;08945 -1;10362 -1;10631 -1;10645 -1;10880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01129 P002.0680;04912 P002.0668;05224 P002.0654;05245 P002.0669;05892 P002.0655;08237 P002.067\
    0;08353 P002.0658;08666 P002.0671;08924 P002.0659;08249 P002.0672;08687 P002.0662;08367 P002.0\
    673;08945 P002.0663;10362 P002.0674;10631 P002.0666;10645 P002.0675;10880 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01126 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-62923) 2097152, degreeTerms% "01126 1;01133 -1;\
    03989 -1;04263 -1;05245 -1;05892 -1;06077 -1;06419 -1;08666 -1;08924 -1;05527 -1;06447 -1;0836\
    7 -1;08945 -1;09646 -1;10234 -1;10645 -1;10880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01133 P002.0680;03989 P002.0681;04263 P002.0653;05245 P002.0669;05892 P002.0655;06077 P002.067\
    7;06419 P002.0657;08666 P002.0671;08924 P002.0659;05527 P002.0682;06447 P002.0661;08367 P002.0\
    673;08945 P002.0663;09646 P002.0679;10234 P002.0665;10645 P002.0675;10880 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01126 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-234131) 4194304, degreeTerms% "01126 1;0112\
    8 -1;05076 -1;05506 -1;08237 -1;08353 -1;06077 -1;06419 -1;08666 -1;08924 -1;09521 -1;0963\
    2 -1;10362 -1;10631 -1;09646 -1;10234 -1;10645 -1;10880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01128 P002.0680;05076 P002.0676;05506 P002.0656;06077 P002.0677;06419 P002.0657;08237 P002.067\
    0;08353 P002.0658;08666 P002.0671;08924 P002.0659;09521 P002.0678;09632 P002.0664;09646 P002.0\
    679;10234 P002.0665;10362 P002.0674;10631 P002.0666;10645 P002.0675;10880 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01126 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2019157) 67108864, degreeTerms% "01126 1;0\
    1127 -1;05104 -1;06096 -1;08249 -1;08687 -1;05527 -1;06447 -1;08367 -1;08945 -1;09521 -1;0\
    9632 -1;10362 -1;10631 -1;09646 -1;10234 -1;10645 -1;10880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01127 P002.0680;05104 P002.0683;06096 P002.0660;05527 P002.0682;06447 P002.0661;08249 P002.067\
    2;08687 P002.0662;08367 P002.0673;08945 P002.0663;09521 P002.0678;09632 P002.0664;09646 P002.0\
    679;10234 P002.0665;10362 P002.0674;10631 P002.0666;10645 P002.0675;10880 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04909 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (408691) 67108864, degreeTerms% "04909 1;04913 -\
    1;16231 -1;16876 -2;18375 -1;18084 -2;18843 -2;21859 -2;22501 -2;25648 -1;25794 -2;26467 -1;21\
    773 -1;21870 -2;22508 -1;25744 -2;25799 -2;26435 -2;26473 -2;27324 -1;27362 -2;27389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04913 R002.0687;16231 R001.0626;16876 R001.0627;16876 R001.0628;18375 R001.0629;18084 R001.063\
    0;18843 R001.0631;21859 R001.0632;22501 R001.0633;18084 R001.0634;21859 R001.0635;18843 R001.0\
    636;22501 R001.0637;25648 R001.0638;25794 R001.0639;25794 R002.0640;26467 R002.0641;21773 R002\
    .0642;21870 R002.0643;21870 R002.0644;22508 R002.0645;25744 R002.0646;25799 R002.0647;26435 R0\
    02.0648;26473 R002.0649;25744 R002.0650;26435 R002.0651;25799 R002.0652;26473 R002.0653;27324 \
    R002.0654;27362 R002.0655;27362 R002.0656;27389 R002.0657"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04909 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (12961) 67108864, degreeTerms% "04909 1;0491\
    2 -1;16233 -1;16876 -1;16883 -1;18375 -1;18087 -1;18843 -1;21862 -2;22501 -2;21767 -1;2185\
    9 -1;25739 -1;25794 -1;26429 -1;26467 -1;18094 -1;21870 -1;18849 -1;22508 -1;25652 -1;2579\
    9 -1;25807 -2;26473 -2;25752 -1;26435 -1;27326 -1;27362 -1;27367 -1;27389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04912 R002.0687;16233 R002.0688;16876 R001.0627;16883 R002.0660;18375 R001.0629;18087 R002.067\
    6;18843 R001.0631;21862 R002.0662;22501 R001.0633;21767 R002.0684;21859 R001.0635;21862 R002.0\
    664;22501 R001.0637;25739 R002.0678;25794 R001.0639;26429 R002.0666;26467 R002.0641;18094 R002\
    .0689;21870 R002.0643;18849 R002.0668;22508 R002.0645;25652 R002.0680;25799 R002.0647;25807 R0\
    02.0670;26473 R002.0649;25752 R002.0686;26435 R002.0651;25807 R002.0672;26473 R002.0653;27326 \
    R002.0682;27362 R002.0655;27367 R002.0674;27389 R002.0657"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04909 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (12961) 67108864, degreeTerms% "04909 1;0491\
    2 -1;16233 -1;16876 -1;16883 -1;18375 -1;21767 -1;21859 -1;21862 -2;22501 -2;18087 -1;1884\
    3 -1;25739 -1;25794 -1;26429 -1;26467 -1;18094 -1;21870 -1;18849 -1;22508 -1;25752 -1;2643\
    5 -1;25807 -2;26473 -2;25652 -1;25799 -1;27326 -1;27362 -1;27367 -1;27389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04912 R002.0687;16233 R002.0688;16876 R001.0627;16883 R002.0660;18375 R001.0629;18087 R002.067\
    6;18843 R001.0631;21862 R002.0662;22501 R001.0633;21767 R002.0684;21859 R001.0635;21862 R002.0\
    664;22501 R001.0637;25739 R002.0678;25794 R001.0639;26429 R002.0666;26467 R002.0641;18094 R002\
    .0689;21870 R002.0643;18849 R002.0668;22508 R002.0645;25652 R002.0680;25799 R002.0647;25807 R0\
    02.0670;26473 R002.0649;25752 R002.0686;26435 R002.0651;25807 R002.0672;26473 R002.0653;27326 \
    R002.0682;27362 R002.0655;27367 R002.0674;27389 R002.0657"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04909 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-418113) 33554432, degreeTerms% "04909 1;04911 \
    -1;17925 -1;18084 -1;18087 -1;18843 -1;21767 -1;21859 -1;21862 -1;22501 -1;25621 -1;25648 -1;2\
    5739 -2;25794 -2;26429 -1;26467 -1;25625 -1;25744 -1;25652 -1;25799 -1;25752 -1;26435 -1;2580\
    7 -1;26473 -1;27297 -1;27324 -1;27326 -2;27362 -2;27367 -1;27389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04911 R002.0687;17925 R002.0675;18084 R001.0630;18087 R002.0676;18843 R001.0631;21767 R002.066\
    1;21859 R001.0632;21862 R002.0662;22501 R001.0633;25621 R002.0677;25648 R001.0638;25739 R002.0\
    678;25794 R001.0639;25739 R002.0665;25794 R002.0640;26429 R002.0666;26467 R002.0641;25625 R002\
    .0679;25744 R002.0646;25652 R002.0680;25799 R002.0647;25752 R002.0669;26435 R002.0648;25807 R0\
    02.0670;26473 R002.0649;27297 R002.0681;27324 R002.0654;27326 R002.0682;27362 R002.0655;27326 \
    R002.0673;27362 R002.0656;27367 R002.0674;27389 R002.0657"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04909 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-418113) 33554432, degreeTerms% "04909 1;04911 \
    -1;17925 -1;18084 -1;21767 -1;21859 -1;18087 -1;18843 -1;21862 -1;22501 -1;25621 -1;25648 -1;2\
    5739 -2;25794 -2;26429 -1;26467 -1;25625 -1;25744 -1;25752 -1;26435 -1;25652 -1;25799 -1;2580\
    7 -1;26473 -1;27297 -1;27324 -1;27326 -2;27362 -2;27367 -1;27389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04911 R002.0687;17925 R002.0675;18084 R001.0630;18087 R002.0676;18843 R001.0631;21767 R002.066\
    1;21859 R001.0632;21862 R002.0662;22501 R001.0633;25621 R002.0677;25648 R001.0638;25739 R002.0\
    678;25794 R001.0639;25739 R002.0665;25794 R002.0640;26429 R002.0666;26467 R002.0641;25625 R002\
    .0679;25744 R002.0646;25652 R002.0680;25799 R002.0647;25752 R002.0669;26435 R002.0648;25807 R0\
    02.0670;26473 R002.0649;27297 R002.0681;27324 R002.0654;27326 R002.0682;27362 R002.0655;27326 \
    R002.0673;27362 R002.0656;27367 R002.0674;27389 R002.0657"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04448


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04909 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1557695) 33554432, degreeTerms% "04909 1;04910 \
    -1;17931 -1;21773 -1;18094 -2;21870 -2;18849 -1;22508 -1;25625 -2;25744 -2;25652 -2;25799 -2;2\
    5752 -2;26435 -2;25807 -2;26473 -2;27297 -1;27324 -1;27326 -2;27362 -2;27367 -1;27389 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04910 R002.0687;17931 R002.0690;21773 R002.0642;18094 R002.0689;21870 R002.0643;18094 R002.066\
    7;21870 R002.0644;18849 R002.0668;22508 R002.0645;25625 R002.0679;25744 R002.0646;25652 R002.0\
    680;25799 R002.0647;25752 R002.0669;26435 R002.0648;25807 R002.0670;26473 R002.0649;25625 R002\
    .0685;25744 R002.0650;25752 R002.0686;26435 R002.0651;25652 R002.0671;25799 R002.0652;25807 R0\
    02.0672;26473 R002.0653;27297 R002.0681;27324 R002.0654;27326 R002.0682;27362 R002.0655;27326 \
    R002.0673;27362 R002.0656;27367 R002.0674;27389 R002.0657"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00341 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-610269) 33554432, degreeTerms% "00341 1;00356 -\
    1;00917 -1;01492 -1;01570 -1;02317 -1;02442 -1;02830 -1;02951 -1;03380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00356 P001.0481;00917 P001.0523;01492 P002.0684;01570 P001.0525;02317 P002.0685;02442 P001.057\
    7;02830 P001.0528;02951 P001.0529;03380 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00341 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1476209) 67108864, degreeTerms% "00341 1;00346 \
    -1;01154 -1;01492 -1;02078 -1;02317 -1;02576 -1;02830 -1;03134 -1;03380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00346 P001.0481;01154 P001.0572;01492 P002.0684;02078 P001.0532;02317 P002.0685;02576 P001.057\
    3;02830 P001.0528;03134 P001.0534;03380 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00341 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-110155) 4194304, degreeTerms% "00341 1;0034\
    3 -1;01196 -1;01570 -1;02078 -1;02317 -1;02652 -1;02951 -1;03134 -1;03380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00343 P001.0481;01196 P001.0535;01570 P001.0525;02078 P001.0532;02317 P002.0685;02652 P001.053\
    6;02951 P001.0529;03134 P001.0534;03380 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00341 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-923665) 16777216, degreeTerms% "00341 1;00342 -\
    1;01872 -1;02442 -1;02576 -1;02830 -1;02652 -1;02951 -1;03134 -1;03380 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00342 P001.0481;01872 P001.0537;02442 P001.0577;02576 P001.0573;02830 P001.0528;02652 P001.053\
    6;02951 P001.0529;03134 P001.0534;03380 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01189 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-701571) 67108864, degreeTerms% "01189 1;01201 -\
    1;04008 -1;05280 -1;04289 -1;05922 -1;05590 -1;08401 -1;06517 -1;08979 -1;06177 -1;08848 -1;06\
    622 -1;09058 -1;09674 -1;10666 -1;10255 -1;10901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01201 P002.0680;04008 P002.0652;04289 P002.0653;05280 P002.0654;05922 P002.0655;05590 P002.065\
    6;06517 P002.0657;08401 P002.0658;08979 P002.0659;06177 P002.0660;06622 P002.0661;08848 P002.0\
    662;09058 P002.0663;09674 P002.0664;10255 P002.0665;10666 P002.0666;10901 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01189 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1722505) 67108864, degreeTerms% "01189 1;01192 \
    -1;04919 -1;05280 -1;05378 -1;05922 -1;08244 -1;08401 -1;08722 -1;08979 -1;08304 -1;08848 -1;0\
    8448 -1;09058 -1;10383 -1;10666 -1;10715 -1;10901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01192 P002.0680;04919 P002.0688;05280 P002.0654;05378 P002.0669;05922 P002.0655;08244 P002.068\
    9;08401 P002.0658;08722 P002.0671;08979 P002.0659;08304 P002.0672;08848 P002.0662;08448 P002.0\
    673;09058 P002.0663;10383 P002.0674;10666 P002.0666;10715 P002.0675;10901 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01189 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1394607) 67108864, degreeTerms% "01189 1;01196 \
    -1;04059 -1;04289 -1;05378 -1;05922 -1;06114 -1;06517 -1;08722 -1;08979 -1;05653 -1;06622 -1;0\
    8448 -1;09058 -1;09714 -1;10255 -1;10715 -1;10901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01196 P002.0680;04059 P002.0681;04289 P002.0653;05378 P002.0669;05922 P002.0655;06114 P002.067\
    7;06517 P002.0657;08722 P002.0671;08979 P002.0659;05653 P002.0682;06622 P002.0661;08448 P002.0\
    673;09058 P002.0663;09714 P002.0679;10255 P002.0665;10715 P002.0675;10901 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01189 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (221793) 67108864, degreeTerms% "01189 1;0119\
    1 -1;05118 -1;05590 -1;08244 -1;08401 -1;06114 -1;06517 -1;08722 -1;08979 -1;09542 -1;0967\
    4 -1;10383 -1;10666 -1;09714 -1;10255 -1;10715 -1;10901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01191 P002.0680;05118 P002.0676;05590 P002.0656;06114 P002.0677;06517 P002.0657;08244 P002.068\
    9;08401 P002.0658;08722 P002.0671;08979 P002.0659;09542 P002.0678;09674 P002.0664;09714 P002.0\
    679;10255 P002.0665;10383 P002.0674;10666 P002.0666;10715 P002.0675;10901 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01189 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-5124565) 67108864, degreeTerms% "01189 1;01190 \
    -1;05188 -1;06177 -1;08304 -1;08848 -1;05653 -1;06622 -1;08448 -1;09058 -1;09542 -1;09674 -1;1\
    0383 -1;10666 -1;09714 -1;10255 -1;10715 -1;10901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01190 P002.0680;05188 P002.0683;06177 P002.0660;05653 P002.0682;06622 P002.0661;08304 P002.067\
    2;08848 P002.0662;08448 P002.0673;09058 P002.0663;09542 P002.0678;09674 P002.0664;09714 P002.0\
    679;10255 P002.0665;10383 P002.0674;10666 P002.0666;10715 P002.0675;10901 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01147 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (165865) 67108864, degreeTerms% "01147 1;01159 -\
    1;03983 -1;04269 -1;05238 -1;05898 -1;05513 -1;06426 -1;08360 -1;08931 -1;06089 -1;06440 -1;08\
    694 -1;08952 -1;09625 -1;10227 -1;10638 -1;10887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01159 P002.0680;03983 P002.0652;04269 R001.0623;05238 P002.0654;05898 R001.0624;05513 P002.065\
    6;06426 P002.0657;08360 P002.0658;08931 P002.0659;06089 P002.0660;06440 P002.0661;08694 P002.0\
    662;08952 P002.0663;09625 P002.0664;10227 P002.0665;10638 P002.0666;10887 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01147 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-65201) 33554432, degreeTerms% "01147 1;01154 -\
    1;03995 -1;04269 -1;05252 -1;05898 -1;06083 -1;06426 -1;08673 -1;08931 -1;05520 -1;06440 -1;08\
    374 -1;08952 -1;09639 -1;10227 -1;10652 -1;10887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01154 P002.0680;03995 P002.0681;04269 R001.0623;05252 P002.0669;05898 R001.0624;06083 P002.067\
    7;06426 P002.0657;08673 P002.0671;08931 P002.0659;05520 P002.0682;06440 P002.0661;08374 P002.0\
    673;08952 P002.0663;09639 P002.0679;10227 P002.0665;10652 P002.0675;10887 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01147 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1202239) 67108864, degreeTerms% "01147 1;0\
    1150 -1;04918 -1;05238 -1;05252 -1;05898 -1;08242 -1;08360 -1;08673 -1;08931 -1;08256 -1;0\
    8694 -1;08374 -1;08952 -1;10369 -1;10638 -1;10652 -1;10887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01150 P002.0680;04918 P002.0668;05238 P002.0654;05252 P002.0669;05898 R001.0624;08242 P002.067\
    0;08360 P002.0658;08673 P002.0671;08931 P002.0659;08256 P002.0672;08694 P002.0662;08374 P002.0\
    673;08952 P002.0663;10369 P002.0674;10638 P002.0666;10652 P002.0675;10887 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01147 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-147039) 33554432, degreeTerms% "01147 1;01149 \
    -1;05083 -1;05513 -1;06083 -1;06426 -1;08242 -1;08360 -1;08673 -1;08931 -1;09514 -1;09625 -1;0\
    9639 -1;10227 -1;10369 -1;10638 -1;10652 -1;10887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01149 P002.0680;05083 P002.0676;05513 P002.0656;06083 P002.0677;06426 P002.0657;08242 P002.067\
    0;08360 P002.0658;08673 P002.0671;08931 P002.0659;09514 P002.0678;09625 P002.0664;09639 P002.0\
    679;10227 P002.0665;10369 P002.0674;10638 P002.0666;10652 P002.0675;10887 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01147 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-804623) 16777216, degreeTerms% "01147 1;01148 \
    -1;05090 -1;06089 -1;05520 -1;06440 -1;08256 -1;08694 -1;08374 -1;08952 -1;09514 -1;09625 -1;0\
    9639 -1;10227 -1;10369 -1;10638 -1;10652 -1;10887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01148 P002.0680;05090 P002.0683;06089 P002.0660;05520 P002.0682;06440 P002.0661;08256 P002.067\
    2;08694 P002.0662;08374 P002.0673;08952 P002.0663;09514 P002.0678;09625 P002.0664;09639 P002.0\
    679;10227 P002.0665;10369 P002.0674;10638 P002.0666;10652 P002.0675;10887 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04914 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1525753) 67108864, degreeTerms% "04914 1;04\
    920 -1;16232 -1;16878 -1;16882 -1;18377 -1;18086 -1;18844 -1;21861 -1;22502 -1;18093 -1;21\
    869 -1;18848 -1;22507 -1;25649 -1;25795 -1;25803 -1;26468 -1;21775 -1;21873 -1;21891 -1;22\
    512 -1;25745 -1;25800 -1;26436 -1;26474 -1;25778 -1;26456 -1;25833 -1;26494 -1;27325 -1;27\
    363 -1;27366 -1;27390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04920 R002.0658;16232 R001.0626;16878 R001.0627;16882 R001.0628;18377 R001.0629;18086 R001.063\
    0;18844 R001.0631;21861 R001.0632;22502 R001.0633;18093 R001.0634;21869 R001.0635;18848 R001.0\
    636;22507 R001.0637;25649 R001.0638;25795 R001.0639;25803 R002.0640;26468 R002.0641;21775 R002\
    .0642;21873 R002.0643;21891 R002.0644;22512 R002.0645;25745 R002.0646;25800 R002.0647;26436 R0\
    02.0648;26474 R002.0649;25778 R002.0650;26456 R002.0651;25833 R002.0652;26494 R002.0653;27325 \
    R002.0654;27363 R002.0655;27366 R002.0656;27390 R002.0657"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04464


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04914 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-105053) 16777216, degreeTerms% "04914 1;04919 -\
    1;16234 -1;16878 -1;16886 -1;18377 -1;18088 -1;18844 -1;21863 -1;22502 -1;21772 -1;21869 -1;21\
    889 -1;22507 -1;25740 -1;25795 -1;26430 -1;26468 -1;18096 -1;21873 -1;18852 -1;22512 -1;25653 \
    -1;25800 -1;25809 -1;26474 -1;25779 -1;26456 -1;25834 -1;26494 -1;27327 -1;27363 -1;27369 -1;2\
    7390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04919 R002.0658;16234 R002.0688;16878 R001.0627;16886 R002.0660;18377 R001.0629;18088 R002.067\
    6;18844 R001.0631;21863 R002.0662;22502 R001.0633;21772 R002.0684;21869 R001.0635;21889 R002.0\
    664;22507 R001.0637;25740 R002.0678;25795 R001.0639;26430 R002.0666;26468 R002.0641;18096 R002\
    .0689;21873 R002.0643;18852 R002.0668;22512 R002.0645;25653 R002.0680;25800 R002.0647;25809 R0\
    02.0670;26474 R002.0649;25779 R002.0686;26456 R002.0651;25834 R002.0672;26494 R002.0653;27327 \
    R002.0682;27363 R002.0655;27369 R002.0674;27390 R002.0657"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04914 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1570191) 67108864, degreeTerms% "04914 1;04\
    918 -1;16241 -1;16882 -1;16886 -1;18377 -1;21768 -1;21861 -1;21863 -1;22502 -1;18110 -1;18\
    848 -1;21889 -1;22507 -1;25748 -1;25803 -1;26430 -1;26468 -1;18111 -1;21891 -1;18852 -1;22\
    512 -1;25754 -1;26436 -1;25809 -1;26474 -1;25665 -1;25833 -1;25834 -1;26494 -1;27333 -1;27\
    366 -1;27369 -1;27390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04918 R002.0658;16241 R002.0659;16882 R001.0628;16886 R002.0660;18377 R001.0629;21768 R002.066\
    1;21861 R001.0632;21863 R002.0662;22502 R001.0633;18110 R002.0663;18848 R001.0636;21889 R002.0\
    664;22507 R001.0637;25748 R002.0665;25803 R002.0640;26430 R002.0666;26468 R002.0641;18111 R002\
    .0667;21891 R002.0644;18852 R002.0668;22512 R002.0645;25754 R002.0669;26436 R002.0648;25809 R0\
    02.0670;26474 R002.0649;25665 R002.0671;25833 R002.0652;25834 R002.0672;26494 R002.0653;27333 \
    R002.0673;27366 R002.0656;27369 R002.0674;27390 R002.0657"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04914 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-306615) 33554432, degreeTerms% "04914 1;04917 -\
    1;17926 -1;18086 -1;18088 -1;18844 -1;21768 -1;21861 -1;21863 -1;22502 -1;25622 -1;25649 -1;25\
    740 -1;25795 -1;25748 -1;25803 -1;26430 -1;26468 -1;25626 -1;25745 -1;25653 -1;25800 -1;25754 \
    -1;26436 -1;25809 -1;26474 -1;27298 -1;27325 -1;27327 -1;27363 -1;27333 -1;27366 -1;27369 -1;2\
    7390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04917 R002.0658;17926 R002.0675;18086 R001.0630;18088 R002.0676;18844 R001.0631;21768 R002.066\
    1;21861 R001.0632;21863 R002.0662;22502 R001.0633;25622 R002.0677;25649 R001.0638;25740 R002.0\
    678;25795 R001.0639;25748 R002.0665;25803 R002.0640;26430 R002.0666;26468 R002.0641;25626 R002\
    .0679;25745 R002.0646;25653 R002.0680;25800 R002.0647;25754 R002.0669;26436 R002.0648;25809 R0\
    02.0670;26474 R002.0649;27298 R002.0681;27325 R002.0654;27327 R002.0682;27363 R002.0655;27333 \
    R002.0673;27366 R002.0656;27369 R002.0674;27390 R002.0657"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04914 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-14253) 67108864, degreeTerms% "04914 1;0491\
    6 -1;17930 -1;18093 -1;21772 -1;21869 -1;18110 -1;18848 -1;21889 -1;22507 -1;25622 -1;2564\
    9 -1;25740 -1;25795 -1;25748 -1;25803 -1;26430 -1;26468 -1;25638 -1;25778 -1;25779 -1;2645\
    6 -1;25665 -1;25833 -1;25834 -1;26494 -1;27298 -1;27325 -1;27327 -1;27363 -1;27333 -1;2736\
    6 -1;27369 -1;27390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04916 R002.0658;17930 R002.0683;18093 R001.0634;21772 R002.0684;21869 R001.0635;18110 R002.066\
    3;18848 R001.0636;21889 R002.0664;22507 R001.0637;25622 R002.0677;25649 R001.0638;25740 R002.0\
    678;25795 R001.0639;25748 R002.0665;25803 R002.0640;26430 R002.0666;26468 R002.0641;25638 R002\
    .0685;25778 R002.0650;25779 R002.0686;26456 R002.0651;25665 R002.0671;25833 R002.0652;25834 R0\
    02.0672;26494 R002.0653;27298 R002.0681;27325 R002.0654;27327 R002.0682;27363 R002.0655;27333 \
    R002.0673;27366 R002.0656;27369 R002.0674;27390 R002.0657"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04914 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-686377) 33554432, degreeTerms% "04914 1;04915 -\
    1;17933 -1;21775 -1;18096 -1;21873 -1;18111 -1;21891 -1;18852 -1;22512 -1;25626 -1;25745 -1;25\
    653 -1;25800 -1;25754 -1;26436 -1;25809 -1;26474 -1;25638 -1;25778 -1;25779 -1;26456 -1;25665 \
    -1;25833 -1;25834 -1;26494 -1;27298 -1;27325 -1;27327 -1;27363 -1;27333 -1;27366 -1;27369 -1;2\
    7390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04915 R002.0658;17933 R002.0690;21775 R002.0642;18096 R002.0689;21873 R002.0643;18111 R002.066\
    7;21891 R002.0644;18852 R002.0668;22512 R002.0645;25626 R002.0679;25745 R002.0646;25653 R002.0\
    680;25800 R002.0647;25754 R002.0669;26436 R002.0648;25809 R002.0670;26474 R002.0649;25638 R002\
    .0685;25778 R002.0650;25779 R002.0686;26456 R002.0651;25665 R002.0671;25833 R002.0652;25834 R0\
    02.0672;26494 R002.0653;27298 R002.0681;27325 R002.0654;27327 R002.0682;27363 R002.0655;27333 \
    R002.0673;27366 R002.0656;27369 R002.0674;27390 R002.0657"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00432 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (12777) 4194304, degreeTerms% "00432 1;00434 -1;0\
    1235 -1;02175 -1;01649 -1;02382 -1;02686 -1;03252 -1;02990 -1;03498 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00434 P001.0571;01235 P001.0531;01649 P001.0524;02175 P001.0532;02382 P001.0526;02686 P001.057\
    3;02990 P001.0528;03252 P001.0534;03498 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (12777) 4194304, degreeTerms% "00432 1;00434 -1;0\
    1235 -1;02175 -1;01649 -1;02382 -1;02686 -1;03252 -1;02990 -1;03498 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00432 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (389173) 16777216, degreeTerms% "00432 1;0044\
    1 -1;00979 -1;01649 -2;02382 -1;02483 -1;02990 -2;03498 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00441 P001.0481;00979 P001.0523;01649 P001.0524;01649 P001.0525;02382 P001.0526;02483 P001.057\
    7;02990 P001.0528;02990 P001.0570;03498 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00432 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1915925) 67108864, degreeTerms% "00432 1;00433 \
    -1;01891 -1;02686 -2;03252 -1;02483 -1;02990 -2;03498 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00433 P001.0481;01891 P001.0537;02483 P001.0577;02686 P001.0573;02990 P001.0528;02686 P001.053\
    6;02990 P001.0570;03252 P001.0534;03498 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01223 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-8892905) 67108864, degreeTerms% "01223 1;01226 \
    -1;04925 -1;05294 -1;05350 -1;05938 -1;08265 -1;08414 -1;08743 -1;08998 -1;08282 -1;08778 -1;0\
    8427 -1;09017 -1;10395 -1;10680 -1;10694 -1;10913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01226 P002.0680;04925 P002.0688;05294 P002.0654;05350 P002.0669;05938 P002.0655;08265 P002.068\
    9;08414 P002.0658;08743 P002.0671;08998 P002.0659;08282 P002.0672;08778 P002.0662;08427 P002.0\
    673;09017 P002.0663;10395 P002.0674;10680 P002.0666;10694 P002.0675;10913 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01223 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4887577) 67108864, degreeTerms% "01223 1;0\
    1235 -1;04020 -1;05294 -1;04305 -1;05938 -1;05597 -1;08414 -1;06531 -1;08998 -1;06152 -1;0\
    8778 -1;06573 -1;09017 -1;09694 -1;10680 -1;10265 -1;10913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01235 P002.0680;04020 P002.0652;04305 P002.0653;05294 P002.0654;05938 P002.0655;05597 P002.065\
    6;06531 P002.0657;08414 P002.0658;08998 P002.0659;06152 P002.0660;06573 P002.0661;08778 P002.0\
    662;09017 P002.0663;09694 P002.0686;10265 P002.0693;10680 P002.0666;10913 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01223 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2236523) 67108864, degreeTerms% "01223 1;0\
    1230 -1;04040 -1;05350 -1;04305 -1;05938 -1;06120 -1;08743 -1;06531 -1;08998 -1;05632 -1;0\
    8427 -1;06573 -1;09017 -1;09686 -1;10694 -1;10265 -1;10913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01230 P002.0680;04040 P002.0681;04305 P002.0653;05350 P002.0669;05938 P002.0655;06120 P002.067\
    7;06531 P002.0657;08743 P002.0671;08998 P002.0659;05632 P002.0682;06573 P002.0661;08427 P002.0\
    673;09017 P002.0663;09686 P002.0679;10265 P002.0693;10694 P002.0675;10913 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01223 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-7258191) 67108864, degreeTerms% "01223 1;0\
    1225 -1;05125 -1;08265 -1;05597 -1;08414 -1;06120 -1;08743 -1;06531 -1;08998 -1;09554 -1;1\
    0395 -1;09694 -1;10680 -1;09686 -1;10694 -1;10265 -1;10913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01225 P002.0680;05125 P002.0676;05597 P002.0656;06120 P002.0677;06531 P002.0657;08265 P002.068\
    9;08414 P002.0658;08743 P002.0671;08998 P002.0659;09554 P002.0694;09694 P002.0686;09686 P002.0\
    679;10265 P002.0693;10395 P002.0674;10680 P002.0666;10694 P002.0675;10913 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01223 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-13325469) 67108864, degreeTerms% "01223 1;\
    01224 -1;05167 -1;08282 -1;06152 -1;08778 -1;05632 -1;08427 -1;06573 -1;09017 -1;09554 -1;\
    10395 -1;09694 -1;10680 -1;09686 -1;10694 -1;10265 -1;10913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01224 P002.0680;05167 P002.0683;06152 P002.0660;05632 P002.0682;06573 P002.0661;08282 P002.067\
    2;08778 P002.0662;08427 P002.0673;09017 P002.0663;09554 P002.0694;09694 P002.0686;09686 P002.0\
    679;10265 P002.0693;10395 P002.0674;10680 P002.0666;10694 P002.0675;10913 P002.0667"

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
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04921 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (115051) 67108864, degreeTerms% "04921 1;04925 -\
    1;16235 -1;16879 -1;16885 -1;18379 -1;18089 -1;18845 -1;21865 -1;22504 -1;18095 -1;21871 -2;18\
    851 -1;22510 -2;25654 -1;25801 -2;25808 -1;26475 -2;21774 -1;21883 -1;25746 -1;26437 -1;25759 \
    -1;26441 -1;25814 -1;26479 -1;27328 -1;27364 -1;27368 -1;27391 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04925 R001.0625;16235 R001.0626;16879 R001.0627;16885 R001.0628;18379 R001.0629;18089 R001.063\
    0;18845 R001.0631;21865 R001.0632;22504 R001.0633;18095 R001.0634;21871 R001.0635;18851 R001.0\
    636;22510 R001.0637;25654 R001.0638;25801 R001.0639;25808 R002.0640;26475 R002.0641;21774 R002\
    .0642;21871 R002.0643;21883 R002.0644;22510 R002.0645;25746 R002.0646;25801 R002.0647;26437 R0\
    02.0648;26475 R002.0649;25759 R002.0650;26441 R002.0651;25814 R002.0652;26479 R002.0653;27328 \
    R002.0654;27364 R002.0655;27368 R002.0656;27391 R002.0657"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04921 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (115051) 67108864, degreeTerms% "04921 1;04925 -\
    1;16235 -1;16879 -1;16885 -1;18379 -1;18089 -1;18845 -1;21865 -1;22504 -1;21774 -1;21871 -2;21\
    883 -1;22510 -2;25746 -1;25801 -2;26437 -1;26475 -2;18095 -1;18851 -1;25654 -1;25808 -1;25759 \
    -1;26441 -1;25814 -1;26479 -1;27328 -1;27364 -1;27368 -1;27391 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04925 R001.0625;16235 R001.0626;16879 R001.0627;16885 R001.0628;18379 R001.0629;18089 R001.063\
    0;18845 R001.0631;21865 R001.0632;22504 R001.0633;18095 R001.0634;21871 R001.0635;18851 R001.0\
    636;22510 R001.0637;25654 R001.0638;25801 R001.0639;25808 R002.0640;26475 R002.0641;21774 R002\
    .0642;21871 R002.0643;21883 R002.0644;22510 R002.0645;25746 R002.0646;25801 R002.0647;26437 R0\
    02.0648;26475 R002.0649;25759 R002.0650;26441 R002.0651;25814 R002.0652;26479 R002.0653;27328 \
    R002.0654;27364 R002.0655;27368 R002.0656;27391 R002.0657"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04464
end
end

/- ENReplay.Batches.Degree.B0070 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04480


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04921 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2121491) 67108864, degreeTerms% "04921 1;04924 \
    -1;16238 -1;16885 -2;18379 -1;21769 -1;21865 -2;22504 -1;18105 -2;18851 -2;21883 -2;22510 -2;2\
    5753 -2;25808 -2;26437 -2;26475 -2;25657 -1;25814 -2;26479 -1;27330 -1;27368 -2;27391 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04924 R002.0658;16238 R002.0659;16885 R001.0628;16885 R002.0660;18379 R001.0629;21769 R002.066\
    1;21865 R001.0632;21865 R002.0662;22504 R001.0633;18105 R002.0663;18851 R001.0636;21883 R002.0\
    664;22510 R001.0637;25753 R002.0665;25808 R002.0640;26437 R002.0666;26475 R002.0641;18105 R002\
    .0667;21883 R002.0644;18851 R002.0668;22510 R002.0645;25753 R002.0669;26437 R002.0648;25808 R0\
    02.0670;26475 R002.0649;25657 R002.0671;25814 R002.0652;25814 R002.0672;26479 R002.0653;27330 \
    R002.0673;27368 R002.0656;27368 R002.0674;27391 R002.0657"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04921 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-5024739) 67108864, degreeTerms% "04921 1;04923 \
    -1;17927 -1;18089 -2;18845 -1;21769 -1;21865 -2;22504 -1;25627 -2;25654 -2;25746 -2;25801 -2;2\
    5753 -2;25808 -2;26437 -2;26475 -2;27299 -1;27328 -2;27364 -1;27330 -1;27368 -2;27391 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04923 R002.0658;17927 R002.0675;18089 R001.0630;18089 R002.0676;18845 R001.0631;21769 R002.066\
    1;21865 R001.0632;21865 R002.0662;22504 R001.0633;25627 R002.0677;25654 R001.0638;25746 R002.0\
    678;25801 R001.0639;25753 R002.0665;25808 R002.0640;26437 R002.0666;26475 R002.0641;25627 R002\
    .0679;25746 R002.0646;25654 R002.0680;25801 R002.0647;25753 R002.0669;26437 R002.0648;25808 R0\
    02.0670;26475 R002.0649;27299 R002.0681;27328 R002.0654;27328 R002.0682;27364 R002.0655;27330 \
    R002.0673;27368 R002.0656;27368 R002.0674;27391 R002.0657"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04921 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3419831) 33554432, degreeTerms% "04921 1;04922 \
    -1;17932 -1;18095 -1;21774 -1;21871 -1;18105 -1;18851 -1;21883 -1;22510 -1;25627 -1;25654 -1;2\
    5746 -1;25801 -1;25753 -1;25808 -1;26437 -1;26475 -1;25630 -1;25759 -2;26441 -1;25657 -1;2581\
    4 -2;26479 -1;27299 -1;27328 -2;27364 -1;27330 -1;27368 -2;27391 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04922 R001.0625;17932 R002.0683;18095 R001.0634;21774 R002.0684;21871 R001.0635;18105 R002.066\
    3;18851 R001.0636;21883 R002.0664;22510 R001.0637;25627 R002.0677;25654 R001.0638;25746 R002.0\
    678;25801 R001.0639;25753 R002.0665;25808 R002.0640;26437 R002.0666;26475 R002.0641;25630 R002\
    .0685;25759 R002.0650;25759 R002.0686;26441 R002.0651;25657 R002.0671;25814 R002.0652;25814 R0\
    02.0672;26479 R002.0653;27299 R002.0681;27328 R002.0654;27328 R002.0682;27364 R002.0655;27330 \
    R002.0673;27368 R002.0656;27368 R002.0674;27391 R002.0657"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04921 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3419831) 33554432, degreeTerms% "04921 1;04922 \
    -1;17932 -1;21774 -1;18095 -1;21871 -1;18105 -1;21883 -1;18851 -1;22510 -1;25627 -1;25746 -1;2\
    5654 -1;25801 -1;25753 -1;26437 -1;25808 -1;26475 -1;25630 -1;25759 -2;26441 -1;25657 -1;2581\
    4 -2;26479 -1;27299 -1;27328 -2;27364 -1;27330 -1;27368 -2;27391 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04922 R001.0625;17932 R002.0683;18095 R001.0634;21774 R002.0684;21871 R001.0635;18105 R002.066\
    3;18851 R001.0636;21883 R002.0664;22510 R001.0637;25627 R002.0677;25654 R001.0638;25746 R002.0\
    678;25801 R001.0639;25753 R002.0665;25808 R002.0640;26437 R002.0666;26475 R002.0641;25630 R002\
    .0685;25759 R002.0650;25759 R002.0686;26441 R002.0651;25657 R002.0671;25814 R002.0652;25814 R0\
    02.0672;26479 R002.0653;27299 R002.0681;27328 R002.0654;27328 R002.0682;27364 R002.0655;27330 \
    R002.0673;27368 R002.0656;27368 R002.0674;27391 R002.0657"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00408 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2377721) 67108864, degreeTerms% "00408 1;00417 \
    -1;00951 -1;01629 -2;02367 -1;02426 -1;02935 -2;03470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00417 P001.0481;00951 P001.0523;01629 P002.0684;01629 R002.0691;02367 R002.0692;02426 P001.057\
    7;02935 P001.0528;02935 P001.0570;03470 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00408 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-352485) 33554432, degreeTerms% "00408 1;00410 -\
    1;01251 -1;01629 -1;02159 -1;02367 -1;02631 -1;02935 -1;03224 -1;03470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00410 P001.0571;01251 P001.0572;01629 P002.0684;02159 P001.0532;02367 R002.0692;02631 P001.057\
    3;02935 P001.0528;03224 P001.0534;03470 P001.0530"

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
noncomputable def row6 : WeightedRow := ⟨mkRat (-352485) 33554432, degreeTerms% "00408 1;00410 -\
    1;01251 -1;01629 -1;02159 -1;02367 -1;02631 -1;02935 -1;03224 -1;03470 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00408 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2299351) 33554432, degreeTerms% "00408 1;00409 \
    -1;01838 -1;02426 -1;02631 -2;02935 -2;03224 -1;03470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00409 P001.0481;01838 P001.0537;02426 P001.0577;02631 P001.0573;02935 P001.0528;02631 P001.053\
    6;02935 P001.0570;03224 P001.0534;03470 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01244 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-80143) 8388608, degreeTerms% "01244 1;01256 -1;\
    04027 -1;05343 -1;04311 -1;05951 -1;05618 -1;08421 -1;06552 -1;09005 -1;06164 -1;08869 -1;0661\
    5 -1;09078 -1;09667 -1;10687 -1;10248 -1;10920 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01256 P002.0680;04027 P002.0652;04311 R001.0623;05343 P002.0654;05951 R001.0624;05618 P002.065\
    6;06552 P002.0657;08421 P002.0658;09005 P002.0659;06164 P002.0660;06615 P002.0661;08869 P002.0\
    662;09078 P002.0663;09667 P002.0664;10248 P002.0665;10687 P002.0666;10920 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01244 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-512695) 16777216, degreeTerms% "01244 1;01247 -\
    1;04929 -1;05343 -1;05392 -1;05951 -1;08277 -1;08421 -1;08764 -1;09005 -1;08316 -1;08869 -1;08\
    468 -1;09078 -1;10402 -1;10687 -1;10722 -1;10920 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01247 P002.0680;04929 P002.0668;05343 P002.0654;05392 P002.0669;05951 R001.0624;08277 P002.067\
    0;08421 P002.0658;08764 P002.0671;09005 P002.0659;08316 P002.0672;08869 P002.0662;08468 P002.0\
    673;09078 P002.0663;10402 P002.0674;10687 P002.0666;10722 P002.0675;10920 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01244 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1679181) 67108864, degreeTerms% "01244 1;0\
    1251 -1;04065 -1;04311 -1;05392 -1;05951 -1;06139 -1;06552 -1;08764 -1;09005 -1;05646 -1;0\
    6615 -1;08468 -1;09078 -1;09707 -1;10248 -1;10722 -1;10920 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01251 P002.0680;04065 P002.0681;04311 R001.0623;05392 P002.0669;05951 R001.0624;06139 P002.067\
    7;06552 P002.0657;08764 P002.0671;09005 P002.0659;05646 P002.0682;06615 P002.0661;08468 P002.0\
    673;09078 P002.0663;09707 P002.0679;10248 P002.0665;10722 P002.0675;10920 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01244 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1134609) 33554432, degreeTerms% "01244 1;01246 \
    -1;05146 -1;05618 -1;08277 -1;08421 -1;06139 -1;06552 -1;08764 -1;09005 -1;09535 -1;09667 -1;1\
    0402 -1;10687 -1;09707 -1;10248 -1;10722 -1;10920 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01246 P002.0680;05146 P002.0676;05618 P002.0656;06139 P002.0677;06552 P002.0657;08277 P002.067\
    0;08421 P002.0658;08764 P002.0671;09005 P002.0659;09535 P002.0678;09667 P002.0664;09707 P002.0\
    679;10248 P002.0665;10402 P002.0674;10687 P002.0666;10722 P002.0675;10920 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01244 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3634931) 67108864, degreeTerms% "01244 1;0\
    1245 -1;05174 -1;06164 -1;08316 -1;08869 -1;05646 -1;06615 -1;08468 -1;09078 -1;09535 -1;0\
    9667 -1;10402 -1;10687 -1;09707 -1;10248 -1;10722 -1;10920 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01245 P002.0680;05174 P002.0683;06164 P002.0660;05646 P002.0682;06615 P002.0661;08316 P002.067\
    2;08869 P002.0662;08468 P002.0673;09078 P002.0663;09535 P002.0678;09667 P002.0664;09707 P002.0\
    679;10248 P002.0665;10402 P002.0674;10687 P002.0666;10722 P002.0675;10920 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04926 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-39529) 2097152, degreeTerms% "04926 1;0493\
    0 -1;16236 -1;16892 -2;18384 -1;18104 -2;18854 -2;21882 -2;22514 -2;25655 -1;25810 -2;2647\
    6 -1;21781 -1;21900 -2;22520 -1;25780 -2;25835 -2;26457 -2;26495 -2;27329 -1;27370 -2;2739\
    2 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04930 R002.0687;16236 R001.0626;16892 R001.0627;16892 R001.0628;18384 R001.0629;18104 R001.063\
    0;18854 R001.0631;21882 R001.0632;22514 R001.0633;18104 R001.0634;21882 R001.0635;18854 R001.0\
    636;22514 R001.0637;25655 R001.0638;25810 R001.0639;25810 R002.0640;26476 R002.0641;21781 R002\
    .0642;21900 R002.0643;21900 R002.0644;22520 R002.0645;25780 R002.0646;25835 R002.0647;26457 R0\
    02.0648;26495 R002.0649;25780 R002.0650;26457 R002.0651;25835 R002.0652;26495 R002.0653;27329 \
    R002.0654;27370 R002.0655;27370 R002.0656;27392 R002.0657"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04926 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-591427) 16777216, degreeTerms% "04926 1;04929 \
    -1;16242 -1;16892 -1;16895 -1;18384 -1;18113 -1;18854 -1;21893 -2;22514 -2;21777 -1;21882 -1;2\
    5755 -1;25810 -1;26438 -1;26476 -1;18116 -1;21900 -1;18857 -1;22520 -1;25666 -1;25835 -1;2583\
    7 -2;26495 -2;25782 -1;26457 -1;27334 -1;27370 -1;27373 -1;27392 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04929 R002.0687;16242 R002.0688;16892 R001.0627;16895 R002.0660;18384 R001.0629;18113 R002.067\
    6;18854 R001.0631;21893 R002.0662;22514 R001.0633;21777 R002.0684;21882 R001.0635;21893 R002.0\
    664;22514 R001.0637;25755 R002.0678;25810 R001.0639;26438 R002.0666;26476 R002.0641;18116 R002\
    .0689;21900 R002.0643;18857 R002.0668;22520 R002.0645;25666 R002.0680;25835 R002.0647;25837 R0\
    02.0670;26495 R002.0649;25782 R002.0686;26457 R002.0651;25837 R002.0672;26495 R002.0653;27334 \
    R002.0682;27370 R002.0655;27373 R002.0674;27392 R002.0657"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04926 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-591427) 16777216, degreeTerms% "04926 1;04929 \
    -1;16242 -1;16892 -1;16895 -1;18384 -1;21777 -1;21882 -1;21893 -2;22514 -2;18113 -1;18854 -1;2\
    5755 -1;25810 -1;26438 -1;26476 -1;18116 -1;21900 -1;18857 -1;22520 -1;25782 -1;26457 -1;2583\
    7 -2;26495 -2;25666 -1;25835 -1;27334 -1;27370 -1;27373 -1;27392 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04929 R002.0687;16242 R002.0688;16892 R001.0627;16895 R002.0660;18384 R001.0629;18113 R002.067\
    6;18854 R001.0631;21893 R002.0662;22514 R001.0633;21777 R002.0684;21882 R001.0635;21893 R002.0\
    664;22514 R001.0637;25755 R002.0678;25810 R001.0639;26438 R002.0666;26476 R002.0641;18116 R002\
    .0689;21900 R002.0643;18857 R002.0668;22520 R002.0645;25666 R002.0680;25835 R002.0647;25837 R0\
    02.0670;26495 R002.0649;25782 R002.0686;26457 R002.0651;25837 R002.0672;26495 R002.0653;27334 \
    R002.0682;27370 R002.0655;27373 R002.0674;27392 R002.0657"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04496


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04926 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (716293) 33554432, degreeTerms% "04926 1;0492\
    8 -1;17935 -1;18104 -1;18113 -1;18854 -1;21777 -1;21882 -1;21893 -1;22514 -1;25628 -1;2565\
    5 -1;25755 -2;25810 -2;26438 -1;26476 -1;25639 -1;25780 -1;25666 -1;25835 -1;25782 -1;2645\
    7 -1;25837 -1;26495 -1;27300 -1;27329 -1;27334 -2;27370 -2;27373 -1;27392 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04928 R002.0687;17935 R002.0675;18104 R001.0630;18113 R002.0676;18854 R001.0631;21777 R002.066\
    1;21882 R001.0632;21893 R002.0662;22514 R001.0633;25628 R002.0677;25655 R001.0638;25755 R002.0\
    678;25810 R001.0639;25755 R002.0665;25810 R002.0640;26438 R002.0666;26476 R002.0641;25639 R002\
    .0679;25780 R002.0646;25666 R002.0680;25835 R002.0647;25782 R002.0669;26457 R002.0648;25837 R0\
    02.0670;26495 R002.0649;27300 R002.0681;27329 R002.0654;27334 R002.0682;27370 R002.0655;27334 \
    R002.0673;27370 R002.0656;27373 R002.0674;27392 R002.0657"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04926 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (716293) 33554432, degreeTerms% "04926 1;0492\
    8 -1;17935 -1;18104 -1;21777 -1;21882 -1;18113 -1;18854 -1;21893 -1;22514 -1;25628 -1;2565\
    5 -1;25755 -2;25810 -2;26438 -1;26476 -1;25639 -1;25780 -1;25782 -1;26457 -1;25666 -1;2583\
    5 -1;25837 -1;26495 -1;27300 -1;27329 -1;27334 -2;27370 -2;27373 -1;27392 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04928 R002.0687;17935 R002.0675;18104 R001.0630;18113 R002.0676;18854 R001.0631;21777 R002.066\
    1;21882 R001.0632;21893 R002.0662;22514 R001.0633;25628 R002.0677;25655 R001.0638;25755 R002.0\
    678;25810 R001.0639;25755 R002.0665;25810 R002.0640;26438 R002.0666;26476 R002.0641;25639 R002\
    .0679;25780 R002.0646;25666 R002.0680;25835 R002.0647;25782 R002.0669;26457 R002.0648;25837 R0\
    02.0670;26495 R002.0649;27300 R002.0681;27329 R002.0654;27334 R002.0682;27370 R002.0655;27334 \
    R002.0673;27370 R002.0656;27373 R002.0674;27392 R002.0657"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04926 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-560163) 16777216, degreeTerms% "04926 1;04927 -\
    1;17939 -1;21781 -1;18116 -2;21900 -2;18857 -1;22520 -1;25639 -2;25780 -2;25666 -2;25835 -2;25\
    782 -2;26457 -2;25837 -2;26495 -2;27300 -1;27329 -1;27334 -2;27370 -2;27373 -1;27392 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04927 R002.0687;17939 R002.0690;21781 R002.0642;18116 R002.0689;21900 R002.0643;18116 R002.066\
    7;21900 R002.0644;18857 R002.0668;22520 R002.0645;25639 R002.0679;25780 R002.0646;25666 R002.0\
    680;25835 R002.0647;25782 R002.0669;26457 R002.0648;25837 R002.0670;26495 R002.0649;25639 R002\
    .0685;25780 R002.0650;25782 R002.0686;26457 R002.0651;25666 R002.0671;25835 R002.0652;25837 R0\
    02.0672;26495 R002.0653;27300 R002.0681;27329 R002.0654;27334 R002.0682;27370 R002.0655;27334 \
    R002.0673;27370 R002.0656;27373 R002.0674;27392 R002.0657"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01263 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (60387) 67108864, degreeTerms% "01263 1;01269 -1;\
    04047 -1;04316 -1;05357 -1;05956 -1;05625 -1;06566 -2;08434 -1;09024 -2;06145 -1;08785 -1;0967\
    9 -1;10260 -1;10701 -1;10926 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01269 P002.0651;04047 P002.0652;04316 R001.0623;05357 P002.0654;05956 R001.0624;05625 P002.065\
    6;06566 P002.0657;08434 P002.0658;09024 P002.0659;06145 P002.0660;06566 P002.0661;08785 P002.0\
    662;09024 P002.0663;09679 P002.0664;10260 P002.0665;10701 P002.0666;10926 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01263 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (60387) 67108864, degreeTerms% "01263 1;01269 -1;\
    04047 -1;04316 -1;05357 -1;05956 -1;06145 -1;06566 -2;08785 -1;09024 -2;05625 -1;08434 -1;0967\
    9 -1;10260 -1;10701 -1;10926 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01269 P002.0651;04047 P002.0652;04316 R001.0623;05357 P002.0654;05956 R001.0624;05625 P002.065\
    6;06566 P002.0657;08434 P002.0658;09024 P002.0659;06145 P002.0660;06566 P002.0661;08785 P002.0\
    662;09024 P002.0663;09679 P002.0664;10260 P002.0665;10701 P002.0666;10926 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01263 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-10333443) 67108864, degreeTerms% "01263 1;0126\
    5 -1;04934 -1;05357 -2;05956 -1;08287 -2;08434 -2;08785 -2;09024 -2;10408 -1;10701 -2;10926 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01265 P002.0651;04934 P002.0668;05357 P002.0654;05357 P002.0669;05956 R001.0624;08287 P002.067\
    0;08434 P002.0658;08785 P002.0671;09024 P002.0659;08287 P002.0672;08785 P002.0662;08434 P002.0\
    673;09024 P002.0663;10408 P002.0674;10701 P002.0666;10701 P002.0675;10926 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01263 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-240265) 4194304, degreeTerms% "01263 1;0126\
    4 -1;05153 -1;05625 -1;06145 -1;06566 -1;08287 -1;08434 -1;08785 -1;09024 -1;09549 -1;0967\
    9 -2;10260 -1;10408 -1;10701 -2;10926 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01264 P002.0651;05153 P002.0676;05625 P002.0656;06145 P002.0677;06566 P002.0657;08287 P002.067\
    0;08434 P002.0658;08785 P002.0671;09024 P002.0659;09549 P002.0678;09679 P002.0664;09679 P002.0\
    679;10260 P002.0665;10408 P002.0674;10701 P002.0666;10701 P002.0675;10926 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01263 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-240265) 4194304, degreeTerms% "01263 1;0126\
    4 -1;05153 -1;06145 -1;05625 -1;06566 -1;08287 -1;08785 -1;08434 -1;09024 -1;09549 -1;0967\
    9 -2;10260 -1;10408 -1;10701 -2;10926 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01264 P002.0651;05153 P002.0676;05625 P002.0656;06145 P002.0677;06566 P002.0657;08287 P002.067\
    0;08434 P002.0658;08785 P002.0671;09024 P002.0659;09549 P002.0678;09679 P002.0664;09679 P002.0\
    679;10260 P002.0665;10408 P002.0674;10701 P002.0666;10701 P002.0675;10926 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04931 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2066235) 67108864, degreeTerms% "04931 1;04935 \
    -1;16239 -1;16893 -1;16894 -1;18385 -1;18106 -1;18855 -1;21884 -1;22515 -1;18107 -1;21886 -2;1\
    8856 -1;22517 -2;25658 -1;25815 -2;25816 -1;26480 -2;21779 -1;21895 -1;25760 -1;26442 -1;2578\
    1 -1;26458 -1;25836 -1;26496 -1;27331 -1;27371 -1;27372 -1;27393 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04935 R001.0625;16239 R001.0626;16893 R001.0627;16894 R001.0628;18385 R001.0629;18106 R001.063\
    0;18855 R001.0631;21884 R001.0632;22515 R001.0633;18107 R001.0634;21886 R001.0635;18856 R001.0\
    636;22517 R001.0637;25658 R001.0638;25815 R001.0639;25816 R002.0640;26480 R002.0641;21779 R002\
    .0642;21886 R002.0643;21895 R002.0644;22517 R002.0645;25760 R002.0646;25815 R002.0647;26442 R0\
    02.0648;26480 R002.0649;25781 R002.0650;26458 R002.0651;25836 R002.0652;26496 R002.0653;27331 \
    R002.0654;27371 R002.0655;27372 R002.0656;27393 R002.0657"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04931 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2066235) 67108864, degreeTerms% "04931 1;04935 \
    -1;16239 -1;16893 -1;16894 -1;18385 -1;18106 -1;18855 -1;21884 -1;22515 -1;21779 -1;21886 -2;2\
    1895 -1;22517 -2;25760 -1;25815 -2;26442 -1;26480 -2;18107 -1;18856 -1;25658 -1;25816 -1;2578\
    1 -1;26458 -1;25836 -1;26496 -1;27331 -1;27371 -1;27372 -1;27393 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04935 R001.0625;16239 R001.0626;16893 R001.0627;16894 R001.0628;18385 R001.0629;18106 R001.063\
    0;18855 R001.0631;21884 R001.0632;22515 R001.0633;18107 R001.0634;21886 R001.0635;18856 R001.0\
    636;22517 R001.0637;25658 R001.0638;25815 R001.0639;25816 R002.0640;26480 R002.0641;21779 R002\
    .0642;21886 R002.0643;21895 R002.0644;22517 R002.0645;25760 R002.0646;25815 R002.0647;26442 R0\
    02.0648;26480 R002.0649;25781 R002.0650;26458 R002.0651;25836 R002.0652;26496 R002.0653;27331 \
    R002.0654;27371 R002.0655;27372 R002.0656;27393 R002.0657"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04931 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1627985) 67108864, degreeTerms% "04931 1;0\
    4934 -1;16243 -1;16894 -2;18385 -1;21778 -1;21884 -2;22515 -1;18114 -2;18856 -2;21895 -2;2\
    2517 -2;25761 -2;25816 -2;26442 -2;26480 -2;25667 -1;25836 -2;26496 -1;27335 -1;27372 -2;2\
    7393 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04934 R002.0658;16243 R002.0659;16894 R001.0628;16894 R002.0660;18385 R001.0629;21778 R002.066\
    1;21884 R001.0632;21884 R002.0662;22515 R001.0633;18114 R002.0663;18856 R001.0636;21895 R002.0\
    664;22517 R001.0637;25761 R002.0665;25816 R002.0640;26442 R002.0666;26480 R002.0641;18114 R002\
    .0667;21895 R002.0644;18856 R002.0668;22517 R002.0645;25761 R002.0669;26442 R002.0648;25816 R0\
    02.0670;26480 R002.0649;25667 R002.0671;25836 R002.0652;25836 R002.0672;26496 R002.0653;27335 \
    R002.0673;27372 R002.0656;27372 R002.0674;27393 R002.0657"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04931 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2288605) 16777216, degreeTerms% "04931 1;0\
    4933 -1;17936 -1;18106 -2;18855 -1;21778 -1;21884 -2;22515 -1;25631 -2;25658 -2;25760 -2;2\
    5815 -2;25761 -2;25816 -2;26442 -2;26480 -2;27301 -1;27331 -2;27371 -1;27335 -1;27372 -2;2\
    7393 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04933 R002.0658;17936 R002.0675;18106 R001.0630;18106 R002.0676;18855 R001.0631;21778 R002.066\
    1;21884 R001.0632;21884 R002.0662;22515 R001.0633;25631 R002.0677;25658 R001.0638;25760 R002.0\
    678;25815 R001.0639;25761 R002.0665;25816 R002.0640;26442 R002.0666;26480 R002.0641;25631 R002\
    .0679;25760 R002.0646;25658 R002.0680;25815 R002.0647;25761 R002.0669;26442 R002.0648;25816 R0\
    02.0670;26480 R002.0649;27301 R002.0681;27331 R002.0654;27331 R002.0682;27371 R002.0655;27335 \
    R002.0673;27372 R002.0656;27372 R002.0674;27393 R002.0657"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04931 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-6256483) 67108864, degreeTerms% "04931 1;0\
    4932 -1;17937 -1;18107 -1;21779 -1;21886 -1;18114 -1;18856 -1;21895 -1;22517 -1;25631 -1;2\
    5658 -1;25760 -1;25815 -1;25761 -1;25816 -1;26442 -1;26480 -1;25640 -1;25781 -2;26458 -1;2\
    5667 -1;25836 -2;26496 -1;27301 -1;27331 -2;27371 -1;27335 -1;27372 -2;27393 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04932 R001.0625;17937 R002.0683;18107 R001.0634;21779 R002.0684;21886 R001.0635;18114 R002.066\
    3;18856 R001.0636;21895 R002.0664;22517 R001.0637;25631 R002.0677;25658 R001.0638;25760 R002.0\
    678;25815 R001.0639;25761 R002.0665;25816 R002.0640;26442 R002.0666;26480 R002.0641;25640 R002\
    .0685;25781 R002.0650;25781 R002.0686;26458 R002.0651;25667 R002.0671;25836 R002.0652;25836 R0\
    02.0672;26496 R002.0653;27301 R002.0681;27331 R002.0654;27331 R002.0682;27371 R002.0655;27335 \
    R002.0673;27372 R002.0656;27372 R002.0674;27393 R002.0657"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04931 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-6256483) 67108864, degreeTerms% "04931 1;0\
    4932 -1;17937 -1;21779 -1;18107 -1;21886 -1;18114 -1;21895 -1;18856 -1;22517 -1;25631 -1;2\
    5760 -1;25658 -1;25815 -1;25761 -1;26442 -1;25816 -1;26480 -1;25640 -1;25781 -2;26458 -1;2\
    5667 -1;25836 -2;26496 -1;27301 -1;27331 -2;27371 -1;27335 -1;27372 -2;27393 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04932 R001.0625;17937 R002.0683;18107 R001.0634;21779 R002.0684;21886 R001.0635;18114 R002.066\
    3;18856 R001.0636;21895 R002.0664;22517 R001.0637;25631 R002.0677;25658 R001.0638;25760 R002.0\
    678;25815 R001.0639;25761 R002.0665;25816 R002.0640;26442 R002.0666;26480 R002.0641;25640 R002\
    .0685;25781 R002.0650;25781 R002.0686;26458 R002.0651;25667 R002.0671;25836 R002.0652;25836 R0\
    02.0672;26496 R002.0653;27301 R002.0681;27331 R002.0654;27331 R002.0682;27371 R002.0655;27335 \
    R002.0673;27372 R002.0656;27372 R002.0674;27393 R002.0657"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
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

end EN.Certificate.ReplayDegreeRows.Rows04496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04512


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1258231) 16777216, degreeTerms% "00018 1;00022 -\
    1;00168 -1;00475 -1;00280 -1;00580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00022 P001.0442;00168 P001.0444;00280 P001.0445;00475 P001.0446;00580 P001.0447"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-670729) 33554432, degreeTerms% "00018 1;00019 -\
    1;00226 -1;00475 -1;00403 -1;00580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00019 P001.0442;00226 P001.0450;00403 P001.0472;00475 P001.0446;00580 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4098063) 33554432, degreeTerms% "00018 1;00032 \
    -1;00120 -1;00280 -1;00403 -1;00580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00032 P001.0442;00120 P001.0471;00280 P001.0445;00403 P001.0472;00580 P001.0447"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00220 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-207611) 16777216, degreeTerms% "00220 1;00221 -\
    1;01014 -1;02523 -1;01420 -1;02776 -1;01961 -1;02724 -1;02243 -1;03059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00221 P001.0464;01014 P001.0474;01961 P001.0456;01420 P001.0466;02243 P001.0457;02523 P001.046\
    7;02724 P001.0458;02776 P001.0517;03059 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00220 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3022607) 67108864, degreeTerms% "00220 1;00223 \
    -1;01084 -1;02523 -1;01905 -1;02776 -1;01380 -1;02724 -1;02153 -1;03059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00223 P001.0464;01084 P001.0460;01380 P001.0454;01905 P002.0640;02153 P001.0455;02523 P001.046\
    7;02724 P001.0458;02776 P001.0517;03059 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00220 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1458871) 67108864, degreeTerms% "00220 1;00229 \
    -1;00865 -1;01420 -1;01905 -1;02776 -1;01242 -1;02243 -1;02153 -1;03059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00229 P001.0464;00865 P002.0641;01242 P001.0453;01905 P002.0640;02153 P001.0455;01420 P001.046\
    6;02243 P001.0457;02776 P001.0517;03059 P001.0459"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00220 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (4389713) 67108864, degreeTerms% "00220 1;00239 -\
    1;00810 -1;01961 -1;01380 -1;02724 -1;01242 -1;02243 -1;02153 -1;03059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00239 P001.0464;00810 P001.0452;01242 P001.0453;01380 P001.0454;02153 P001.0455;01961 P001.045\
    6;02243 P001.0457;02724 P001.0458;03059 P001.0459"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01074 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1641083) 33554432, degreeTerms% "01074 1;01075 \
    -1;04942 -1;05469 -1;07076 -1;08334 -1;06028 -1;06364 -1;08645 -1;08903 -1;09494 -1;09603 -1;0\
    9793 -1;10046 -1;09575 -1;09733 -1;10010 -1;10205 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01075 P001.0608;04942 P002.0644;06028 P001.0617;05469 P001.0629;06364 P001.0618;07076 P001.063\
    5;08645 P001.0619;08334 R001.0461;08903 P001.0620;09494 P002.0643;09575 P001.0621;09603 P002.0\
    642;09733 P001.0622;09793 P002.0647;10010 P001.0623;10046 P001.0632;10205 P001.0624"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01074 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (703675) 67108864, degreeTerms% "01074 1;0108\
    4 -1;03963 -1;05469 -1;05194 -1;08334 -1;04246 -1;06364 -1;05865 -1;08903 -1;06000 -1;0960\
    3 -1;08571 -1;10046 -1;06299 -1;09733 -1;08762 -1;10205 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01084 P001.0608;03963 P001.0625;04246 P001.0610;05194 P001.0626;05865 P001.0612;06000 P001.062\
    7;06299 P001.0614;08571 P001.0628;08762 P001.0616;05469 P001.0629;06364 P001.0618;08334 R001.0\
    461;08903 P001.0620;09603 P002.0642;09733 P001.0622;10046 P001.0632;10205 P001.0624"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01074 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-40871) 4194304, degreeTerms% "01074 1;01080 -1;\
    04741 -1;07076 -1;05194 -1;08334 -1;05144 -1;08645 -1;05865 -1;08903 -1;07093 -1;09793 -1;0857\
    1 -1;10046 -1;08275 -1;10010 -1;08762 -1;10205 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01080 P001.0608;04741 P001.0633;05144 P001.0611;05194 P001.0626;05865 P001.0612;07093 P001.063\
    4;08275 P001.0615;08571 P001.0628;08762 P001.0616;07076 P001.0635;08645 P001.0619;08334 R001.0\
    461;08903 P001.0620;09793 P002.0647;10010 P001.0623;10046 P001.0632;10205 P001.0624"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01074 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2517397) 33554432, degreeTerms% "01074 1;0\
    1089 -1;03924 -1;06028 -1;04246 -1;06364 -1;05144 -1;08645 -1;05865 -1;08903 -1;05450 -1;0\
    9575 -1;06299 -1;09733 -1;08275 -1;10010 -1;08762 -1;10205 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01089 P001.0608;03924 P001.0609;04246 P001.0610;05144 P001.0611;05865 P001.0612;05450 P002.064\
    6;06299 P001.0614;08275 P001.0615;08762 P001.0616;06028 P001.0617;06364 P001.0618;08645 P001.0\
    619;08903 P001.0620;09575 P001.0621;09733 P001.0622;10010 P001.0623;10205 P001.0624"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01074 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-910531) 67108864, degreeTerms% "01074 1;01077 \
    -1;04969 -1;09494 -1;06000 -1;09603 -1;07093 -1;09793 -1;08571 -1;10046 -1;05450 -1;09575 -1;0\
    6299 -1;09733 -1;08275 -1;10010 -1;08762 -1;10205 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01077 P001.0608;04969 P001.0637;05450 P002.0646;06000 P001.0627;06299 P001.0614;07093 P001.063\
    4;08275 P001.0615;08571 P001.0628;08762 P001.0616;09494 P002.0643;09575 P001.0621;09603 P002.0\
    642;09733 P001.0622;09793 P002.0647;10010 P001.0623;10046 P001.0632;10205 P001.0624"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1650895) 16777216, degreeTerms% "00017 1;0003\
    1 -1;00119 -1;00279 -1;00399 -1;00579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00031 P001.0442;00119 P001.0448;00279 P001.0445;00399 P001.0449;00579 P001.0447"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1477135) 67108864, degreeTerms% "00017 1;0002\
    1 -1;00167 -1;00279 -1;00474 -1;00579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00021 P001.0442;00167 P001.0444;00279 P001.0445;00474 P001.0446;00579 P001.0447"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2215083) 33554432, degreeTerms% "00017 1;0001\
    8 -1;00216 -1;00399 -1;00474 -1;00579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00018 P001.0442;00216 P001.0450;00399 P001.0449;00474 P001.0446;00579 P001.0447"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-64847) 33554432, degreeTerms% "00162 1;00168 -\
    1;00753 -1;01282 -1;01108 -1;02031 -1;01833 -1;02626 -1;02029 -1;03022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00168 P001.0464;00753 P001.0465;01108 P001.0453;01833 P001.0461;02029 P001.0455;01282 P001.046\
    6;02031 P001.0457;02626 P001.0463;03022 P001.0459"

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

end EN.Certificate.ReplayDegreeRows.Rows04512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04528


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4350741) 67108864, degreeTerms% "00162 1;00163 \
    -1;01007 -1;01282 -1;01835 -1;02031 -1;02514 -1;02626 -1;02621 -1;03022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00163 P001.0464;01007 P001.0468;01835 P001.0607;01282 P001.0466;02031 P001.0457;02514 P001.046\
    2;02621 P001.0458;02626 P001.0463;03022 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (157275) 33554432, degreeTerms% "00162 1;0017\
    0 -1;00750 -1;01108 -1;01835 -1;02031 -1;01273 -1;02029 -1;02621 -1;03022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00170 P001.0451;00750 P001.0484;01108 P001.0453;01273 P001.0454;02029 P001.0455;01835 P001.060\
    7;02031 P001.0457;02621 P001.0458;03022 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-6311) 33554432, degreeTerms% "00162 1;00165 -1;\
    00998 -1;01833 -1;02514 -1;02626 -1;01273 -1;02029 -1;02621 -1;03022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00165 P001.0451;00998 P001.0460;01273 P001.0454;01833 P001.0461;02029 P001.0455;02514 P001.046\
    2;02621 P001.0458;02626 P001.0463;03022 P001.0459"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01000 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1269025) 16777216, degreeTerms% "01000 1;01014 -\
    1;03899 -1;05414 -1;04211 -1;06259 -1;05068 -1;08231 -1;05823 -1;08714 -1;06052 -1;09537 -1;06\
    383 -1;09708 -1;08617 -1;09983 -1;08888 -1;10180 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01014 P001.0608;03899 P001.0609;04211 P001.0610;05068 P001.0611;05823 P001.0612;05414 P001.061\
    3;06259 P001.0614;08231 P001.0615;08714 P001.0616;06052 P001.0617;06383 P001.0618;08617 P001.0\
    619;08888 P001.0620;09537 P001.0621;09708 P001.0622;09983 P001.0623;10180 P001.0624"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01000 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2954093) 33554432, degreeTerms% "01000 1;01002 \
    -1;04941 -1;05414 -1;05971 -1;06259 -1;07015 -1;08231 -1;08540 -1;08714 -1;09495 -1;09537 -1;0\
    9601 -1;09708 -1;09763 -1;09983 -1;10031 -1;10180 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01002 P001.0608;04941 P001.0637;05414 P001.0613;05971 R002.0693;06259 P001.0614;07015 P001.063\
    4;08231 P001.0615;08540 P001.0628;08714 P001.0616;09495 P005.1611;09537 P001.0621;09601 P001.0\
    631;09708 P001.0622;09763 P001.0636;09983 P001.0623;10031 P001.0632;10180 P001.0624"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01000 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2192265) 67108864, degreeTerms% "01000 1;01009 \
    -1;03950 -1;04211 -1;05971 -1;06259 -1;05172 -1;05823 -1;08540 -1;08714 -1;05479 -1;06383 -1;0\
    9601 -1;09708 -1;08314 -1;08888 -1;10031 -1;10180 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01009 P001.0608;03950 R002.0694;04211 P001.0610;05172 P001.0626;05823 P001.0612;05971 R002.069\
    3;06259 P001.0614;08540 P001.0628;08714 P001.0616;05479 P001.0629;06383 P001.0618;08314 P001.0\
    630;08888 P001.0620;09601 P001.0631;09708 P001.0622;10031 P001.0632;10180 P001.0624"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01000 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2758771) 33554432, degreeTerms% "01000 1;01005 \
    -1;04697 -1;05068 -1;07015 -1;08231 -1;05172 -1;05823 -1;08540 -1;08714 -1;07040 -1;08617 -1;0\
    9763 -1;09983 -1;08314 -1;08888 -1;10031 -1;10180 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01005 P001.0608;04697 P001.0633;05068 P001.0611;05172 P001.0626;05823 P001.0612;07015 P001.063\
    4;08231 P001.0615;08540 P001.0628;08714 P001.0616;07040 P001.0635;08617 P001.0619;08314 P001.0\
    630;08888 P001.0620;09763 P001.0636;09983 P001.0623;10031 P001.0632;10180 P001.0624"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01000 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (11037) 8388608, degreeTerms% "01000 1;01001 -1;0\
    4987 -1;06052 -1;09495 -1;09537 -1;05479 -1;06383 -1;09601 -1;09708 -1;07040 -1;08617 -1;0976\
    3 -1;09983 -1;08314 -1;08888 -1;10031 -1;10180 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01001 P001.0608;04987 P001.0639;06052 P001.0617;05479 P001.0629;06383 P001.0618;07040 P001.063\
    5;08617 P001.0619;08314 P001.0630;08888 P001.0620;09495 P005.1611;09537 P001.0621;09601 P001.0\
    631;09708 P001.0622;09763 P001.0636;09983 P001.0623;10031 P001.0632;10180 P001.0624"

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
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04936 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1326945) 67108864, degreeTerms% "04936 1;04942 -\
    1;16244 -1;16896 -1;17014 -1;18439 -1;17991 -1;18452 -1;21903 -1;22531 -1;18200 -1;22153 -1;19\
    025 -1;22718 -1;25620 -1;25747 -1;25991 -1;26552 -1;22039 -1;22166 -1;24690 -1;25768 -1;22665 \
    -1;22739 -1;26536 -1;26591 -1;27403 -1;27435 -1;27495 -1;27595 -1;27549 -1;27604 -1;27675 -1;2\
    7717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04942 R002.0695;16244 R002.0696;16896 R002.0697;17014 R002.0698;18439 R002.0699;17991 R002.070\
    0;18452 R002.0701;21903 R002.0702;22531 R002.0703;18200 R002.0704;22153 R002.0705;19025 R002.0\
    706;22718 R002.0707;25620 R002.0708;25747 R002.0709;25991 R002.0710;26552 R002.0711;22039 R002\
    .0712;22166 R002.0713;24690 R002.0714;25768 R002.0715;22665 R002.0716;22739 R002.0717;26536 R0\
    02.0718;26591 R002.0719;27403 R002.0720;27435 R002.0721;27495 R002.0722;27595 R002.0723;27549 \
    R002.0724;27604 R002.0725;27675 R002.0726;27717 R002.0727"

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
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04936 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-650737) 67108864, degreeTerms% "04936 1;04941 -\
    1;16254 -1;16896 -1;18009 -1;18439 -1;17025 -1;18452 -1;21916 -1;22531 -1;22028 -1;22153 -1;22\
    654 -1;22718 -1;24696 -1;25747 -1;26497 -1;26552 -1;18210 -1;22166 -1;25632 -1;25768 -1;19043 \
    -1;22739 -1;26021 -1;26591 -1;27415 -1;27435 -1;27540 -1;27595 -1;27504 -1;27604 -1;27684 -1;2\
    7717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04941 R002.0695;16254 R002.0728;16896 R002.0697;18009 R002.0729;18439 R002.0699;17025 R002.073\
    0;18452 R002.0701;21916 R002.0731;22531 R002.0703;22028 R002.0732;22153 R002.0705;22654 R002.0\
    733;22718 R002.0707;24696 R002.0734;25747 R002.0709;26497 R002.0735;26552 R002.0711;18210 R002\
    .0736;22166 R002.0713;25632 R002.0737;25768 R002.0715;19043 R002.0738;22739 R002.0717;26021 R0\
    02.0739;26591 R002.0719;27415 R002.0740;27435 R002.0721;27540 R002.0741;27595 R002.0723;27504 \
    R002.0742;27604 R002.0725;27684 R002.0743;27717 R002.0727"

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
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04936 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-6007465) 67108864, degreeTerms% "04936 1;0\
    4940 -1;16688 -1;17014 -1;18009 -1;18439 -1;21785 -1;21903 -1;21916 -1;22531 -1;18920 -1;1\
    9025 -1;22654 -1;22718 -1;25958 -1;25991 -1;26497 -1;26552 -1;24476 -1;24690 -1;25632 -1;2\
    5768 -1;25973 -1;26536 -1;26021 -1;26591 -1;27461 -1;27495 -1;27540 -1;27595 -1;27626 -1;2\
    7675 -1;27684 -1;27717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04940 R002.0695;16688 R002.0744;17014 R002.0698;18009 R002.0729;18439 R002.0699;21785 R002.074\
    5;21903 R002.0702;21916 R002.0731;22531 R002.0703;18920 R002.0746;19025 R002.0706;22654 R002.0\
    733;22718 R002.0707;25958 R002.0747;25991 R002.0710;26497 R002.0735;26552 R002.0711;24476 R002\
    .0748;24690 R002.0714;25632 R002.0737;25768 R002.0715;25973 R002.0749;26536 R002.0718;26021 R0\
    02.0739;26591 R002.0719;27461 R002.0750;27495 R002.0722;27540 R002.0741;27595 R002.0723;27626 \
    R002.0751;27675 R002.0726;27684 R002.0743;27717 R002.0727"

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
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04936 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (3727593) 67108864, degreeTerms% "04936 1;04\
    939 -1;16673 -1;17991 -1;17025 -1;18452 -1;21785 -1;21903 -1;21916 -1;22531 -1;24462 -1;25\
    620 -1;24696 -1;25747 -1;25958 -1;25991 -1;26497 -1;26552 -1;18929 -1;22665 -1;19043 -1;22\
    739 -1;25973 -1;26536 -1;26021 -1;26591 -1;27449 -1;27549 -1;27504 -1;27604 -1;27626 -1;27\
    675 -1;27684 -1;27717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04939 R002.0695;16673 R002.0752;17991 R002.0700;17025 R002.0730;18452 R002.0701;21785 R002.074\
    5;21903 R002.0702;21916 R002.0731;22531 R002.0703;24462 R002.0753;25620 R002.0708;24696 R002.0\
    734;25747 R002.0709;25958 R002.0747;25991 R002.0710;26497 R002.0735;26552 R002.0711;18929 R002\
    .0754;22665 R002.0716;19043 R002.0738;22739 R002.0717;25973 R002.0749;26536 R002.0718;26021 R0\
    02.0739;26591 R002.0719;27449 R002.0755;27549 R002.0724;27504 R002.0742;27604 R002.0725;27626 \
    R002.0751;27675 R002.0726;27684 R002.0743;27717 R002.0727"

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
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04936 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-429503) 67108864, degreeTerms% "04936 1;04\
    938 -1;17963 -1;18200 -1;22028 -1;22153 -1;18920 -1;19025 -1;22654 -1;22718 -1;24462 -1;25\
    620 -1;24696 -1;25747 -1;25958 -1;25991 -1;26497 -1;26552 -1;27394 -1;27403 -1;27415 -1;27\
    435 -1;27461 -1;27495 -1;27540 -1;27595 -1;27449 -1;27549 -1;27504 -1;27604 -1;27626 -1;27\
    675 -1;27684 -1;27717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04938 R002.0695;17963 R002.0756;18200 R002.0704;22028 R002.0732;22153 R002.0705;18920 R002.074\
    6;19025 R002.0706;22654 R002.0733;22718 R002.0707;24462 R002.0753;25620 R002.0708;24696 R002.0\
    734;25747 R002.0709;25958 R002.0747;25991 R002.0710;26497 R002.0735;26552 R002.0711;27394 R002\
    .0757;27403 R002.0720;27415 R002.0740;27435 R002.0721;27461 R002.0750;27495 R002.0722;27540 R0\
    02.0741;27595 R002.0723;27449 R002.0755;27549 R002.0724;27504 R002.0742;27604 R002.0725;27626 \
    R002.0751;27675 R002.0726;27684 R002.0743;27717 R002.0727"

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
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04936 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-750417) 33554432, degreeTerms% "04936 1;04\
    937 -1;17973 -1;22039 -1;18210 -1;22166 -1;24476 -1;24690 -1;25632 -1;25768 -1;18929 -1;22\
    665 -1;19043 -1;22739 -1;25973 -1;26536 -1;26021 -1;26591 -1;27394 -1;27403 -1;27415 -1;27\
    435 -1;27461 -1;27495 -1;27540 -1;27595 -1;27449 -1;27549 -1;27504 -1;27604 -1;27626 -1;27\
    675 -1;27684 -1;27717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04937 R002.0695;17973 R002.0758;22039 R002.0712;18210 R002.0736;22166 R002.0713;24476 R002.074\
    8;24690 R002.0714;25632 R002.0737;25768 R002.0715;18929 R002.0754;22665 R002.0716;19043 R002.0\
    738;22739 R002.0717;25973 R002.0749;26536 R002.0718;26021 R002.0739;26591 R002.0719;27394 R002\
    .0757;27403 R002.0720;27415 R002.0740;27435 R002.0721;27461 R002.0750;27495 R002.0722;27540 R0\
    02.0741;27595 R002.0723;27449 R002.0755;27549 R002.0724;27504 R002.0742;27604 R002.0725;27626 \
    R002.0751;27675 R002.0726;27684 R002.0743;27717 R002.0727"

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
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-13642501) 67108864, degreeTerms% "00048 1;0005\
    7 -1;00141 -1;00338 -1;00329 -1;00611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00057 P001.0442;00141 P001.0448;00329 P001.0445;00338 P001.0449;00611 P001.0447"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-7297) 262144, degreeTerms% "00048 1;00049 -1;0\
    0190 -1;00338 -1;00490 -1;00611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00049 P001.0442;00190 P001.0450;00338 P001.0449;00490 P001.0446;00611 P001.0447"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04528
end
end

/- ENReplay.Batches.Degree.B0071 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04544


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (205) 32768, degreeTerms% "00048 1;00052 -1;0018\
    1 -1;00329 -1;00490 -1;00611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00052 P001.0442;00181 P001.0444;00329 P001.0445;00490 P001.0446;00611 P001.0447"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-7234239) 67108864, degreeTerms% "00184 1;00203 \
    -1;00771 -1;01319 -1;01144 -1;02068 -1;01865 -1;02647 -1;02108 -1;03037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00203 P001.0464;00771 P001.0452;01144 P001.0453;01319 P001.0454;02068 P001.0455;01865 P001.045\
    6;02108 P001.0457;02647 P001.0458;03037 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (3708461) 67108864, degreeTerms% "00184 1;00187 -\
    1;01028 -1;01319 -1;01851 -1;02068 -1;02530 -1;02647 -1;02697 -1;03037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00187 P001.0464;01028 P001.0460;01319 P001.0454;01851 P002.0640;02068 P001.0455;02530 P001.046\
    2;02647 P001.0458;02697 P001.0463;03037 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (2493877) 67108864, degreeTerms% "00184 1;00193 -\
    1;00787 -1;01144 -1;01851 -1;02068 -1;01331 -1;02108 -1;02697 -1;03037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00193 P001.0464;00787 P002.0641;01144 P001.0453;01851 P002.0640;02068 P001.0455;01331 P001.046\
    6;02108 P001.0457;02697 P001.0463;03037 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1873851) 33554432, degreeTerms% "00184 1;00185 -\
    1;01040 -1;01865 -1;02530 -1;02647 -1;01331 -1;02108 -1;02697 -1;03037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00185 P001.0464;01040 P001.0468;01865 P001.0456;01331 P001.0466;02108 P001.0457;02530 P001.046\
    2;02647 P001.0458;02697 P001.0463;03037 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01021 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1024663) 16777216, degreeTerms% "01021 1;01035 -\
    1;03906 -1;05426 -1;04224 -1;06266 -1;05082 -1;08243 -1;05836 -1;08721 -1;06038 -1;09544 -1;06\
    369 -1;09715 -1;08624 -1;09990 -1;08895 -1;10187 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01035 P001.0608;03906 P001.0609;04224 P001.0610;05082 P001.0611;05836 P001.0612;05426 P001.061\
    3;06266 P001.0614;08243 P001.0615;08721 P001.0616;06038 P001.0617;06369 P001.0618;08624 P001.0\
    619;08895 P001.0620;09544 P001.0621;09715 P001.0622;09990 P001.0623;10187 P001.0624"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01021 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (502505) 67108864, degreeTerms% "01021 1;0102\
    3 -1;04948 -1;05426 -1;05977 -1;06266 -1;07035 -1;08243 -1;08546 -1;08721 -1;09498 -1;0954\
    4 -1;09608 -1;09715 -1;09790 -1;09990 -1;10038 -1;10187 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01023 P001.0608;04948 P001.0637;05426 P001.0613;05977 R002.0693;06266 P001.0614;07035 P001.063\
    4;08243 P001.0615;08546 P001.0628;08721 P001.0616;09498 P002.0643;09544 P001.0621;09608 P002.0\
    642;09715 P001.0622;09790 P001.0636;09990 P001.0623;10038 P001.0632;10187 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01021 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-22631) 262144, degreeTerms% "01021 1;01030 -1;0\
    3956 -1;04224 -1;05977 -1;06266 -1;05179 -1;05836 -1;08546 -1;08721 -1;05472 -1;06369 -1;0960\
    8 -1;09715 -1;08326 -1;08895 -1;10038 -1;10187 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01030 P001.0608;03956 R002.0694;04224 P001.0610;05179 P001.0626;05836 P001.0612;05977 R002.069\
    3;06266 P001.0614;08546 P001.0628;08721 P001.0616;05472 P001.0629;06369 P001.0618;08326 P001.0\
    630;08895 P001.0620;09608 P002.0642;09715 P001.0622;10038 P001.0632;10187 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01021 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1030799) 67108864, degreeTerms% "01021 1;01026 \
    -1;04716 -1;05082 -1;07035 -1;08243 -1;05179 -1;05836 -1;08546 -1;08721 -1;07053 -1;08624 -1;0\
    9790 -1;09990 -1;08326 -1;08895 -1;10038 -1;10187 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01026 P001.0608;04716 P001.0633;05082 P001.0611;05179 P001.0626;05836 P001.0612;07035 P001.063\
    4;08243 P001.0615;08546 P001.0628;08721 P001.0616;07053 P001.0635;08624 P001.0619;08326 P001.0\
    630;08895 P001.0620;09790 P001.0636;09990 P001.0623;10038 P001.0632;10187 P001.0624"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01021 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4274449) 33554432, degreeTerms% "01021 1;01022 \
    -1;04963 -1;06038 -1;09498 -1;09544 -1;05472 -1;06369 -1;09608 -1;09715 -1;07053 -1;08624 -1;0\
    9790 -1;09990 -1;08326 -1;08895 -1;10038 -1;10187 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01022 P001.0608;04963 P002.0644;06038 P001.0617;05472 P001.0629;06369 P001.0618;07053 P001.063\
    5;08624 P001.0619;08326 P001.0630;08895 P001.0620;09498 P002.0643;09544 P001.0621;09608 P002.0\
    642;09715 P001.0622;09790 P001.0636;09990 P001.0623;10038 P001.0632;10187 P001.0624"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04943 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1098267) 33554432, degreeTerms% "04943 1;04\
    949 -1;16245 -1;16898 -1;17016 -1;18440 -1;17993 -1;18454 -1;21905 -1;22532 -1;18202 -1;22\
    154 -1;19026 -1;22719 -1;25622 -1;25748 -1;25992 -1;26553 -1;22041 -1;22169 -1;24684 -1;25\
    769 -1;22669 -1;22743 -1;26537 -1;26592 -1;27404 -1;27436 -1;27496 -1;27596 -1;27550 -1;27\
    605 -1;27676 -1;27718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04949 R002.0695;16245 R002.0696;16898 R002.0697;17016 R002.0698;18440 R002.0699;17993 R002.070\
    0;18454 R002.0701;21905 R002.0702;22532 R002.0703;18202 R002.0704;22154 R002.0705;19026 R002.0\
    706;22719 R002.0707;25622 R002.0708;25748 R002.0709;25992 R002.0710;26553 R002.0711;22041 R002\
    .0712;22169 R002.0713;24684 R002.0714;25769 R002.0715;22669 R002.0716;22743 R002.0717;26537 R0\
    02.0718;26592 R002.0719;27404 R002.0720;27436 R002.0721;27496 R002.0722;27596 R002.0723;27550 \
    R002.0724;27605 R002.0725;27676 R002.0726;27718 R002.0727"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04943 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1707145) 33554432, degreeTerms% "04943 1;0\
    4948 -1;16255 -1;16898 -1;18010 -1;18440 -1;17027 -1;18454 -1;21917 -1;22532 -1;22029 -1;2\
    2154 -1;22655 -1;22719 -1;24699 -1;25748 -1;26498 -1;26553 -1;18212 -1;22169 -1;25633 -1;2\
    5769 -1;19046 -1;22743 -1;26023 -1;26592 -1;27416 -1;27436 -1;27541 -1;27596 -1;27505 -1;2\
    7605 -1;27685 -1;27718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04948 R002.0695;16255 R002.0728;16898 R002.0697;18010 R002.0729;18440 R002.0699;17027 R002.073\
    0;18454 R002.0701;21917 R002.0731;22532 R002.0703;22029 R002.0732;22154 R002.0705;22655 R002.0\
    733;22719 R002.0707;24699 R002.0734;25748 R002.0709;26498 R002.0735;26553 R002.0711;18212 R002\
    .0736;22169 R002.0713;25633 R002.0759;25769 R002.0715;19046 R002.0738;22743 R002.0717;26023 R0\
    02.0739;26592 R002.0719;27416 R002.0760;27436 R002.0721;27541 R002.0741;27596 R002.0723;27505 \
    R002.0742;27605 R002.0725;27685 R002.0743;27718 R002.0727"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04943 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (3125633) 67108864, degreeTerms% "04943 1;04\
    947 -1;16689 -1;17016 -1;18010 -1;18440 -1;21786 -1;21905 -1;21917 -1;22532 -1;18921 -1;19\
    026 -1;22655 -1;22719 -1;25959 -1;25992 -1;26498 -1;26553 -1;24474 -1;24684 -1;25633 -1;25\
    769 -1;25977 -1;26537 -1;26023 -1;26592 -1;27462 -1;27496 -1;27541 -1;27596 -1;27627 -1;27\
    676 -1;27685 -1;27718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04947 R002.0695;16689 R002.0744;17016 R002.0698;18010 R002.0729;18440 R002.0699;21786 R002.074\
    5;21905 R002.0702;21917 R002.0731;22532 R002.0703;18921 R002.0746;19026 R002.0706;22655 R002.0\
    733;22719 R002.0707;25959 R002.0747;25992 R002.0710;26498 R002.0735;26553 R002.0711;24474 R002\
    .0748;24684 R002.0714;25633 R002.0759;25769 R002.0715;25977 R002.0749;26537 R002.0718;26023 R0\
    02.0739;26592 R002.0719;27462 R002.0750;27496 R002.0722;27541 R002.0741;27596 R002.0723;27627 \
    R002.0751;27676 R002.0726;27685 R002.0743;27718 R002.0727"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04943 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1648597) 67108864, degreeTerms% "04943 1;0\
    4946 -1;16678 -1;17993 -1;17027 -1;18454 -1;21786 -1;21905 -1;21917 -1;22532 -1;24466 -1;2\
    5622 -1;24699 -1;25748 -1;25959 -1;25992 -1;26498 -1;26553 -1;18932 -1;22669 -1;19046 -1;2\
    2743 -1;25977 -1;26537 -1;26023 -1;26592 -1;27454 -1;27550 -1;27505 -1;27605 -1;27627 -1;2\
    7676 -1;27685 -1;27718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04946 R002.0695;16678 R002.0752;17993 R002.0700;17027 R002.0730;18454 R002.0701;21786 R002.074\
    5;21905 R002.0702;21917 R002.0731;22532 R002.0703;24466 R002.0753;25622 R002.0708;24699 R002.0\
    734;25748 R002.0709;25959 R002.0747;25992 R002.0710;26498 R002.0735;26553 R002.0711;18932 R002\
    .0754;22669 R002.0716;19046 R002.0738;22743 R002.0717;25977 R002.0749;26537 R002.0718;26023 R0\
    02.0739;26592 R002.0719;27454 R002.0755;27550 R002.0724;27505 R002.0742;27605 R002.0725;27627 \
    R002.0751;27676 R002.0726;27685 R002.0743;27718 R002.0727"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04943 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (889949) 33554432, degreeTerms% "04943 1;04945 -\
    1;17964 -1;18202 -1;22029 -1;22154 -1;18921 -1;19026 -1;22655 -1;22719 -1;24466 -1;25622 -1;24\
    699 -1;25748 -1;25959 -1;25992 -1;26498 -1;26553 -1;27395 -1;27404 -1;27416 -1;27436 -1;27462 \
    -1;27496 -1;27541 -1;27596 -1;27454 -1;27550 -1;27505 -1;27605 -1;27627 -1;27676 -1;27685 -1;2\
    7718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04945 R002.0695;17964 R002.0756;18202 R002.0704;22029 R002.0732;22154 R002.0705;18921 R002.074\
    6;19026 R002.0706;22655 R002.0733;22719 R002.0707;24466 R002.0753;25622 R002.0708;24699 R002.0\
    734;25748 R002.0709;25959 R002.0747;25992 R002.0710;26498 R002.0735;26553 R002.0711;27395 R002\
    .0761;27404 R002.0720;27416 R002.0760;27436 R002.0721;27462 R002.0750;27496 R002.0722;27541 R0\
    02.0741;27596 R002.0723;27454 R002.0755;27550 R002.0724;27505 R002.0742;27605 R002.0725;27627 \
    R002.0751;27676 R002.0726;27685 R002.0743;27718 R002.0727"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04943 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3024611) 67108864, degreeTerms% "04943 1;0\
    4944 -1;17968 -1;22041 -1;18212 -1;22169 -1;24474 -1;24684 -1;25633 -1;25769 -1;18932 -1;2\
    2669 -1;19046 -1;22743 -1;25977 -1;26537 -1;26023 -1;26592 -1;27395 -1;27404 -1;27416 -1;2\
    7436 -1;27462 -1;27496 -1;27541 -1;27596 -1;27454 -1;27550 -1;27505 -1;27605 -1;27627 -1;2\
    7676 -1;27685 -1;27718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04944 R002.0695;17968 R002.0762;22041 R002.0712;18212 R002.0736;22169 R002.0713;24474 R002.074\
    8;24684 R002.0714;25633 R002.0759;25769 R002.0715;18932 R002.0754;22669 R002.0716;19046 R002.0\
    738;22743 R002.0717;25977 R002.0749;26537 R002.0718;26023 R002.0739;26592 R002.0719;27395 R002\
    .0761;27404 R002.0720;27416 R002.0760;27436 R002.0721;27462 R002.0750;27496 R002.0722;27541 R0\
    02.0741;27596 R002.0723;27454 R002.0755;27550 R002.0724;27505 R002.0742;27605 R002.0725;27627 \
    R002.0751;27676 R002.0726;27685 R002.0743;27718 R002.0727"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04560


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00254 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-313633) 8388608, degreeTerms% "00254 1;0025\
    5 -1;01069 -1;02551 -1;01399 -1;02758 -2;01924 -1;02185 -1;03079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00255 P001.0451;01069 P001.0475;01399 P001.0454;01924 P001.0461;02185 P001.0455;02551 P001.047\
    6;02758 P001.0458;02758 P001.0463;03079 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00254 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-313633) 8388608, degreeTerms% "00254 1;0025\
    5 -1;01069 -1;02551 -1;01924 -1;02758 -2;01399 -1;02185 -1;03079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00255 P001.0451;01069 P001.0475;01399 P001.0454;01924 P001.0461;02185 P001.0455;02551 P001.047\
    6;02758 P001.0458;02758 P001.0463;03079 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00254 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-54359) 8388608, degreeTerms% "00254 1;00260 -1;\
    00847 -1;01399 -1;01924 -1;02758 -1;01262 -1;02185 -2;03079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00260 P001.0451;00847 P001.0452;01262 P001.0453;01399 P001.0454;02185 P001.0455;01924 P001.045\
    6;02185 P001.0457;02758 P001.0458;03079 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00254 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-54359) 8388608, degreeTerms% "00254 1;00260 -1;\
    00847 -1;01924 -1;01399 -1;02758 -1;01262 -1;02185 -2;03079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00260 P001.0451;00847 P001.0452;01262 P001.0453;01399 P001.0454;02185 P001.0455;01924 P001.045\
    6;02185 P001.0457;02758 P001.0458;03079 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01055 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1772043) 8388608, degreeTerms% "01055 1;01057 -\
    1;04953 -1;05433 -1;07029 -1;08271 -1;05984 -1;06280 -1;08565 -1;08756 -1;09506 -1;09563 -1;09\
    779 -1;10004 -1;09594 -1;09727 -1;10017 -1;10199 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01057 P001.0608;04953 P001.0637;05433 P001.0613;05984 P001.0627;06280 P001.0614;07029 P001.063\
    4;08271 P001.0615;08565 P001.0628;08756 P001.0616;09506 R001.0451;09563 P001.0621;09594 P002.0\
    642;09727 P001.0622;09779 P001.0636;10004 P001.0623;10017 P001.0632;10199 P001.0624"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01055 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (177737) 2097152, degreeTerms% "01055 1;01069 -1;\
    03918 -1;05433 -1;05096 -1;08271 -1;04240 -1;06280 -1;05852 -1;08756 -1;06013 -1;09563 -1;0858\
    3 -1;10004 -1;06320 -1;09727 -1;08790 -1;10199 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01069 P001.0608;03918 P001.0609;04240 P001.0610;05096 P001.0611;05852 P001.0612;05433 P001.061\
    3;06280 P001.0614;08271 P001.0615;08756 P001.0616;06013 P001.0617;06320 P001.0618;08583 P001.0\
    619;08790 P001.0620;09563 P001.0621;09727 P001.0622;10004 P001.0623;10199 P001.0624"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01055 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-427597) 16777216, degreeTerms% "01055 1;01060 -\
    1;04723 -1;07029 -1;05096 -1;08271 -1;05151 -1;08565 -1;05852 -1;08756 -1;07067 -1;09779 -1;08\
    583 -1;10004 -1;08285 -1;10017 -1;08790 -1;10199 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01060 P001.0608;04723 P001.0633;05096 P001.0611;05151 P001.0626;05852 P001.0612;07029 P001.063\
    4;08271 P001.0615;08565 P001.0628;08756 P001.0616;07067 P001.0635;08583 P001.0619;08285 P001.0\
    630;08790 P001.0620;09779 P001.0636;10004 P001.0623;10017 P001.0632;10199 P001.0624"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01055 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-9536319) 67108864, degreeTerms% "01055 1;01064 \
    -1;03937 -1;05984 -1;04240 -1;06280 -1;05151 -1;08565 -1;05852 -1;08756 -1;05460 -1;09594 -1;0\
    6320 -1;09727 -1;08285 -1;10017 -1;08790 -1;10199 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01064 P001.0608;03937 P001.0625;04240 P001.0610;05151 P001.0626;05852 P001.0612;05984 P001.062\
    7;06280 P001.0614;08565 P001.0628;08756 P001.0616;05460 P001.0629;06320 P001.0618;08285 P001.0\
    630;08790 P001.0620;09594 P002.0642;09727 P001.0622;10017 P001.0632;10199 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01055 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (935707) 67108864, degreeTerms% "01055 1;0105\
    6 -1;04980 -1;09506 -1;06013 -1;09563 -1;07067 -1;09779 -1;08583 -1;10004 -1;05460 -1;0959\
    4 -1;06320 -1;09727 -1;08285 -1;10017 -1;08790 -1;10199 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01056 P001.0608;04980 P001.0639;06013 P001.0617;05460 P001.0629;06320 P001.0618;07067 P001.063\
    5;08583 P001.0619;08285 P001.0630;08790 P001.0620;09506 R001.0451;09563 P001.0621;09594 P002.0\
    642;09727 P001.0622;09779 P001.0636;10004 P001.0623;10017 P001.0632;10199 P001.0624"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04950 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (12113) 8388608, degreeTerms% "04950 1;04953 \
    -1;16246 -1;16899 -1;17017 -1;18441 -2;17994 -1;21906 -1;22533 -1;18205 -1;22155 -2;19028 \
    -1;22721 -2;25624 -1;25750 -2;25996 -1;26558 -2;22030 -1;24691 -1;22656 -1;26503 -1;27407 \
    -1;27437 -1;27497 -1;27597 -2;27542 -1;27677 -1;27719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04953 R002.0763;16246 R002.0696;16899 R002.0697;17017 R002.0698;18441 R002.0699;17994 R002.070\
    0;18441 R002.0701;21906 R002.0702;22533 R002.0703;18205 R002.0704;22155 R002.0705;19028 R002.0\
    706;22721 R002.0707;25624 R002.0708;25750 R002.0709;25996 R002.0710;26558 R002.0711;22030 R002\
    .0712;22155 R002.0713;24691 R002.0714;25750 R002.0715;22656 R002.0716;22721 R002.0717;26503 R0\
    02.0718;26558 R002.0719;27407 R002.0720;27437 R002.0721;27497 R002.0722;27597 R002.0723;27542 \
    R002.0724;27597 R002.0725;27677 R002.0726;27719 R002.0727"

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
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04950 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (12113) 8388608, degreeTerms% "04950 1;0495\
    3 -1;16246 -1;16899 -1;17994 -1;18441 -2;17017 -1;21906 -1;22533 -1;22030 -1;22155 -2;2265\
    6 -1;22721 -2;24691 -1;25750 -2;26503 -1;26558 -2;18205 -1;25624 -1;19028 -1;25996 -1;2740\
    7 -1;27437 -1;27542 -1;27597 -2;27497 -1;27677 -1;27719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04953 R002.0763;16246 R002.0696;16899 R002.0697;17017 R002.0698;18441 R002.0699;17994 R002.070\
    0;18441 R002.0701;21906 R002.0702;22533 R002.0703;18205 R002.0704;22155 R002.0705;19028 R002.0\
    706;22721 R002.0707;25624 R002.0708;25750 R002.0709;25996 R002.0710;26558 R002.0711;22030 R002\
    .0712;22155 R002.0713;24691 R002.0714;25750 R002.0715;22656 R002.0716;22721 R002.0717;26503 R0\
    02.0718;26558 R002.0719;27407 R002.0720;27437 R002.0721;27497 R002.0722;27597 R002.0723;27542 \
    R002.0724;27597 R002.0725;27677 R002.0726;27719 R002.0727"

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
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04950 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (112205) 8388608, degreeTerms% "04950 1;0495\
    2 -1;16676 -1;17017 -1;17994 -1;18441 -1;21787 -1;21906 -2;22533 -1;18922 -1;19028 -1;2265\
    6 -1;22721 -1;25961 -2;25996 -2;26503 -2;26558 -2;24465 -1;24691 -1;25624 -1;25750 -1;2745\
    2 -1;27497 -1;27542 -1;27597 -1;27628 -1;27677 -2;27719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04952 R002.0763;16676 R002.0744;17017 R002.0698;17994 R002.0729;18441 R002.0699;21787 R002.074\
    5;21906 R002.0702;21906 R002.0731;22533 R002.0703;18922 R002.0746;19028 R002.0706;22656 R002.0\
    733;22721 R002.0707;25961 R002.0747;25996 R002.0710;26503 R002.0735;26558 R002.0711;24465 R002\
    .0748;24691 R002.0714;25624 R002.0759;25750 R002.0715;25961 R002.0749;26503 R002.0718;25996 R0\
    02.0739;26558 R002.0719;27452 R002.0764;27497 R002.0722;27542 R002.0741;27597 R002.0723;27628 \
    R002.0751;27677 R002.0726;27677 R002.0743;27719 R002.0727"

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
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04950 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (112205) 8388608, degreeTerms% "04950 1;0495\
    2 -1;16676 -1;17994 -1;17017 -1;18441 -1;21787 -1;21906 -2;22533 -1;24465 -1;25624 -1;2469\
    1 -1;25750 -1;25961 -2;25996 -2;26503 -2;26558 -2;18922 -1;22656 -1;19028 -1;22721 -1;2745\
    2 -1;27542 -1;27497 -1;27597 -1;27628 -1;27677 -2;27719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04952 R002.0763;16676 R002.0744;17017 R002.0698;17994 R002.0729;18441 R002.0699;21787 R002.074\
    5;21906 R002.0702;21906 R002.0731;22533 R002.0703;18922 R002.0746;19028 R002.0706;22656 R002.0\
    733;22721 R002.0707;25961 R002.0747;25996 R002.0710;26503 R002.0735;26558 R002.0711;24465 R002\
    .0748;24691 R002.0714;25624 R002.0759;25750 R002.0715;25961 R002.0749;26503 R002.0718;25996 R0\
    02.0739;26558 R002.0719;27452 R002.0764;27497 R002.0722;27542 R002.0741;27597 R002.0723;27628 \
    R002.0751;27677 R002.0726;27677 R002.0743;27719 R002.0727"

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
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04950 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1722985) 67108864, degreeTerms% "04950 1;04951 \
    -1;17967 -1;18205 -1;22030 -1;22155 -1;18922 -1;19028 -1;22656 -1;22721 -1;24465 -1;25624 -1;2\
    4691 -1;25750 -1;25961 -1;25996 -1;26503 -1;26558 -1;27397 -1;27407 -2;27437 -1;27452 -2;2749\
    7 -2;27542 -2;27597 -2;27628 -1;27677 -2;27719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04951 R002.0763;17967 R002.0756;18205 R002.0704;22030 R002.0732;22155 R002.0705;18922 R002.074\
    6;19028 R002.0706;22656 R002.0733;22721 R002.0707;24465 R002.0753;25624 R002.0708;24691 R002.0\
    734;25750 R002.0709;25961 R002.0747;25996 R002.0710;26503 R002.0735;26558 R002.0711;27397 R002\
    .0765;27407 R002.0720;27407 R002.0740;27437 R002.0721;27452 R002.0764;27497 R002.0722;27542 R0\
    02.0741;27597 R002.0723;27452 R002.0755;27542 R002.0724;27497 R002.0742;27597 R002.0725;27628 \
    R002.0751;27677 R002.0726;27677 R002.0743;27719 R002.0727"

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
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04950 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1722985) 67108864, degreeTerms% "04950 1;04951 \
    -1;17967 -1;22030 -1;18205 -1;22155 -1;24465 -1;24691 -1;25624 -1;25750 -1;18922 -1;22656 -1;1\
    9028 -1;22721 -1;25961 -1;26503 -1;25996 -1;26558 -1;27397 -1;27407 -2;27437 -1;27452 -2;2749\
    7 -2;27542 -2;27597 -2;27628 -1;27677 -2;27719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04951 R002.0763;17967 R002.0756;18205 R002.0704;22030 R002.0732;22155 R002.0705;18922 R002.074\
    6;19028 R002.0706;22656 R002.0733;22721 R002.0707;24465 R002.0753;25624 R002.0708;24691 R002.0\
    734;25750 R002.0709;25961 R002.0747;25996 R002.0710;26503 R002.0735;26558 R002.0711;27397 R002\
    .0765;27407 R002.0720;27407 R002.0740;27437 R002.0721;27452 R002.0764;27497 R002.0722;27542 R0\
    02.0741;27597 R002.0723;27452 R002.0755;27542 R002.0724;27497 R002.0742;27597 R002.0725;27628 \
    R002.0751;27677 R002.0726;27677 R002.0743;27719 R002.0727"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01095 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-789245) 2097152, degreeTerms% "01095 1;01096 -\
    1;04960 -1;05457 -1;07089 -1;08293 -1;06009 -1;06315 -1;08591 -1;08798 -1;09503 -1;09589 -1;09\
    797 -1;10025 -1;09587 -1;09740 -1;10024 -1;10212 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01096 P001.0608;04960 P002.0644;06009 P001.0617;05457 P001.0629;06315 P001.0618;07089 P001.063\
    5;08591 P001.0619;08293 R001.0461;08798 P001.0620;09503 P002.0643;09587 P001.0621;09589 P002.0\
    642;09740 P001.0622;09797 P002.0647;10024 P001.0623;10025 P001.0632;10212 P001.0624"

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

end EN.Certificate.ReplayDegreeRows.Rows04560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04576


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01095 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-930229) 16777216, degreeTerms% "01095 1;01102 -\
    1;03945 -1;05457 -1;05159 -1;08293 -1;04252 -1;06315 -1;05871 -1;08798 -1;06006 -1;09589 -1;08\
    590 -1;10025 -1;06313 -1;09740 -1;08797 -1;10212 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01102 P001.0608;03945 P001.0625;04252 P001.0610;05159 P001.0626;05871 P001.0612;06006 P001.062\
    7;06313 P001.0614;08590 P001.0628;08797 P001.0616;05457 P001.0629;06315 P001.0618;08293 R001.0\
    461;08798 P001.0620;09589 P002.0642;09740 P001.0622;10025 P001.0632;10212 P001.0624"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01095 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-7241755) 33554432, degreeTerms% "01095 1;01099 \
    -1;04748 -1;07089 -1;05159 -1;08293 -1;05158 -1;08591 -1;05871 -1;08798 -1;07087 -1;09797 -1;0\
    8590 -1;10025 -1;08292 -1;10024 -1;08797 -1;10212 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01099 P001.0608;04748 P001.0633;05158 P001.0611;05159 P001.0626;05871 P001.0612;07087 P001.063\
    4;08292 P001.0615;08590 P001.0628;08797 P001.0616;07089 P001.0635;08591 P001.0619;08293 R001.0\
    461;08798 P001.0620;09797 P002.0647;10024 P001.0623;10025 P001.0632;10212 P001.0624"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01095 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-18282577) 33554432, degreeTerms% "01095 1;0\
    1103 -1;03944 -1;06009 -1;04252 -1;06315 -1;05158 -1;08591 -1;05871 -1;08798 -1;05455 -1;0\
    9587 -1;06313 -1;09740 -1;08292 -1;10024 -1;08797 -1;10212 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01103 P002.0645;03944 P001.0609;04252 P001.0610;05158 P001.0611;05871 P001.0612;05455 P002.064\
    6;06313 P001.0614;08292 P001.0615;08797 P001.0616;06009 P001.0617;06315 P001.0618;08591 P001.0\
    619;08798 P001.0620;09587 P001.0621;09740 P001.0622;10024 P001.0623;10212 P001.0624"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01095 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2281563) 33554432, degreeTerms% "01095 1;01097 \
    -1;04956 -1;09503 -1;06006 -1;09589 -1;07087 -1;09797 -1;08590 -1;10025 -1;05455 -1;09587 -1;0\
    6313 -1;09740 -1;08292 -1;10024 -1;08797 -1;10212 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01097 P002.0645;04956 P002.0649;05455 P002.0646;06006 P001.0627;06313 P001.0614;07087 P001.063\
    4;08292 P001.0615;08590 P001.0628;08797 P001.0616;09503 P002.0643;09587 P001.0621;09589 P002.0\
    642;09740 P001.0622;09797 P002.0647;10024 P001.0623;10025 P001.0632;10212 P001.0624"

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
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04954 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (965453) 16777216, degreeTerms% "04954 1;0496\
    0 -1;16247 -1;16901 -1;17020 -1;18443 -1;17995 -1;18447 -1;21907 -1;22534 -1;18203 -1;2215\
    8 -1;19031 -1;22725 -1;25623 -1;25751 -1;25998 -1;26559 -1;22035 -1;22161 -1;24694 -1;2575\
    7 -1;22661 -1;22728 -1;26511 -1;26566 -1;27409 -1;27438 -1;27498 -1;27598 -1;27546 -1;2760\
    1 -1;27678 -1;27720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04960 R002.0695;16247 R002.0696;16901 R002.0697;17020 R002.0698;18443 R002.0699;17995 R002.070\
    0;18447 R002.0701;21907 R002.0702;22534 R002.0703;18203 R002.0704;22158 R002.0705;19031 R002.0\
    706;22725 R002.0707;25623 R002.0708;25751 R002.0709;25998 R002.0710;26559 R002.0711;22035 R002\
    .0712;22161 R002.0713;24694 R002.0714;25757 R002.0715;22661 R002.0716;22728 R002.0717;26511 R0\
    02.0718;26566 R002.0719;27409 R002.0720;27438 R002.0721;27498 R002.0722;27598 R002.0723;27546 \
    R002.0724;27601 R002.0725;27678 R002.0726;27720 R002.0727"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04954 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-616371) 67108864, degreeTerms% "04954 1;04959 -\
    1;16251 -1;16901 -1;18005 -1;18443 -1;17022 -1;18447 -1;21912 -1;22534 -1;22032 -1;22158 -1;22\
    659 -1;22725 -1;24685 -1;25751 -1;26504 -1;26559 -1;18208 -1;22161 -1;25629 -1;25757 -1;19034 \
    -1;22728 -1;26003 -1;26566 -1;27412 -1;27438 -1;27543 -1;27598 -1;27501 -1;27601 -1;27681 -1;2\
    7720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04959 R002.0695;16251 R002.0728;16901 R002.0697;18005 R002.0729;18443 R002.0699;17022 R002.073\
    0;18447 R002.0701;21912 R002.0731;22534 R002.0703;22032 R002.0732;22158 R002.0705;22659 R002.0\
    733;22725 R002.0707;24685 R002.0734;25751 R002.0709;26504 R002.0735;26559 R002.0711;18208 R002\
    .0736;22161 R002.0713;25629 R002.0737;25757 R002.0715;19034 R002.0738;22728 R002.0717;26003 R0\
    02.0739;26566 R002.0719;27412 R002.0740;27438 R002.0721;27543 R002.0741;27598 R002.0723;27501 \
    R002.0742;27601 R002.0725;27681 R002.0743;27720 R002.0727"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04954 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (477177) 67108864, degreeTerms% "04954 1;0495\
    8 -1;16690 -1;17020 -1;18005 -1;18443 -1;21788 -1;21907 -1;21912 -1;22534 -1;18924 -1;1903\
    1 -1;22659 -1;22725 -1;25963 -1;25998 -1;26504 -1;26559 -1;24478 -1;24694 -1;25629 -1;2575\
    7 -1;25966 -1;26511 -1;26003 -1;26566 -1;27463 -1;27498 -1;27543 -1;27598 -1;27629 -1;2767\
    8 -1;27681 -1;27720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04958 R002.0695;16690 R002.0744;17020 R002.0698;18005 R002.0729;18443 R002.0699;21788 R002.074\
    5;21907 R002.0702;21912 R002.0731;22534 R002.0703;18924 R002.0746;19031 R002.0706;22659 R002.0\
    733;22725 R002.0707;25963 R002.0747;25998 R002.0710;26504 R002.0735;26559 R002.0711;24478 R002\
    .0748;24694 R002.0714;25629 R002.0737;25757 R002.0715;25966 R002.0749;26511 R002.0718;26003 R0\
    02.0739;26566 R002.0719;27463 R002.0750;27498 R002.0722;27543 R002.0741;27598 R002.0723;27629 \
    R002.0751;27678 R002.0726;27681 R002.0743;27720 R002.0727"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04954 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1930795) 33554432, degreeTerms% "04954 1;04957 -\
    1;16677 -1;17995 -1;17022 -1;18447 -1;21788 -1;21907 -1;21912 -1;22534 -1;24464 -1;25623 -1;24\
    685 -1;25751 -1;25963 -1;25998 -1;26504 -1;26559 -1;18926 -1;22661 -1;19034 -1;22728 -1;25966 \
    -1;26511 -1;26003 -1;26566 -1;27451 -1;27546 -1;27501 -1;27601 -1;27629 -1;27678 -1;27681 -1;2\
    7720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04957 R002.0695;16677 R002.0752;17995 R002.0700;17022 R002.0730;18447 R002.0701;21788 R002.074\
    5;21907 R002.0702;21912 R002.0731;22534 R002.0703;24464 R002.0753;25623 R002.0708;24685 R002.0\
    734;25751 R002.0709;25963 R002.0747;25998 R002.0710;26504 R002.0735;26559 R002.0711;18926 R002\
    .0754;22661 R002.0716;19034 R002.0738;22728 R002.0717;25966 R002.0749;26511 R002.0718;26003 R0\
    02.0739;26566 R002.0719;27451 R002.0755;27546 R002.0724;27501 R002.0742;27601 R002.0725;27629 \
    R002.0751;27678 R002.0726;27681 R002.0743;27720 R002.0727"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04954 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1103381) 33554432, degreeTerms% "04954 1;04956 -\
    1;17965 -1;18203 -1;22032 -1;22158 -1;18924 -1;19031 -1;22659 -1;22725 -1;24464 -1;25623 -1;24\
    685 -1;25751 -1;25963 -1;25998 -1;26504 -1;26559 -1;27396 -1;27409 -1;27412 -1;27438 -1;27463 \
    -1;27498 -1;27543 -1;27598 -1;27451 -1;27546 -1;27501 -1;27601 -1;27629 -1;27678 -1;27681 -1;2\
    7720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04956 R002.0695;17965 R002.0756;18203 R002.0704;22032 R002.0732;22158 R002.0705;18924 R002.074\
    6;19031 R002.0706;22659 R002.0733;22725 R002.0707;24464 R002.0753;25623 R002.0708;24685 R002.0\
    734;25751 R002.0709;25963 R002.0747;25998 R002.0710;26504 R002.0735;26559 R002.0711;27396 R002\
    .0757;27409 R002.0720;27412 R002.0740;27438 R002.0721;27463 R002.0750;27498 R002.0722;27543 R0\
    02.0741;27598 R002.0723;27451 R002.0755;27546 R002.0724;27501 R002.0742;27601 R002.0725;27629 \
    R002.0751;27678 R002.0726;27681 R002.0743;27720 R002.0727"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04954 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (187233) 67108864, degreeTerms% "04954 1;0495\
    5 -1;17971 -1;22035 -1;18208 -1;22161 -1;24478 -1;24694 -1;25629 -1;25757 -1;18926 -1;2266\
    1 -1;19034 -1;22728 -1;25966 -1;26511 -1;26003 -1;26566 -1;27396 -1;27409 -1;27412 -1;2743\
    8 -1;27463 -1;27498 -1;27543 -1;27598 -1;27451 -1;27546 -1;27501 -1;27601 -1;27629 -1;2767\
    8 -1;27681 -1;27720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04955 R002.0695;17971 R002.0758;22035 R002.0712;18208 R002.0736;22161 R002.0713;24478 R002.074\
    8;24694 R002.0714;25629 R002.0737;25757 R002.0715;18926 R002.0754;22661 R002.0716;19034 R002.0\
    738;22728 R002.0717;25966 R002.0749;26511 R002.0718;26003 R002.0739;26566 R002.0719;27396 R002\
    .0757;27409 R002.0720;27412 R002.0740;27438 R002.0721;27463 R002.0750;27498 R002.0722;27543 R0\
    02.0741;27598 R002.0723;27451 R002.0755;27546 R002.0724;27501 R002.0742;27601 R002.0725;27629 \
    R002.0751;27678 R002.0726;27681 R002.0743;27720 R002.0727"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00052 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (3199839) 33554432, degreeTerms% "00052 1;00053 \
    -1;00191 -1;00493 -1;00339 -1;00614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00053 P001.0599;00191 P001.0444;00339 P001.0445;00493 P001.0446;00614 P001.0447"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (3199839) 33554432, degreeTerms% "00052 1;00053 \
    -1;00191 -1;00493 -1;00339 -1;00614 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00052 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-9664979) 33554432, degreeTerms% "00052 1;0006\
    0 -1;00147 -1;00339 -2;00614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00060 P001.0442;00147 P001.0448;00339 P001.0445;00339 P001.0449;00614 P001.0447"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00185 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (285075) 8388608, degreeTerms% "00185 1;0018\
    6 -1;01047 -1;02531 -1;01341 -1;02703 -1;01871 -1;02648 -1;02111 -1;03038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00186 P001.0464;01047 P001.0468;01871 P001.0456;01341 P001.0466;02111 P001.0457;02531 P001.046\
    2;02648 P001.0458;02703 P001.0463;03038 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00185 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (407019) 67108864, degreeTerms% "00185 1;00188 -\
    1;01029 -1;02531 -1;01852 -1;02703 -1;01320 -1;02648 -1;02069 -1;03038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00188 P001.0464;01029 P001.0460;01320 P001.0454;01852 P002.0640;02069 P001.0455;02531 P001.046\
    2;02648 P001.0458;02703 P001.0463;03038 P001.0459"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00185 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-49465) 33554432, degreeTerms% "00185 1;00194 -\
    1;00791 -1;01341 -1;01852 -1;02703 -1;01145 -1;02111 -1;02069 -1;03038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00194 P001.0464;00791 P002.0641;01145 P001.0453;01852 P002.0640;02069 P001.0455;01341 P001.046\
    6;02111 P001.0457;02703 P001.0463;03038 P001.0459"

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

end EN.Certificate.ReplayDegreeRows.Rows04576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04592


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00185 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-508849) 67108864, degreeTerms% "00185 1;00204 -\
    1;00773 -1;01871 -1;01320 -1;02648 -1;01145 -1;02111 -1;02069 -1;03038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00204 P001.0464;00773 P001.0452;01145 P001.0453;01320 P001.0454;02069 P001.0455;01871 P001.045\
    6;02111 P001.0457;02648 P001.0458;03038 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01019 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-579867) 16777216, degreeTerms% "01019 1;01020 -\
    1;04967 -1;05475 -1;07055 -1;08329 -1;06041 -1;06371 -1;08625 -1;08896 -1;09497 -1;09609 -1;09\
    789 -1;10039 -1;09542 -1;09714 -1;09989 -1;10186 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01020 P001.0608;04967 P002.0644;06041 P001.0617;05475 P001.0629;06371 P001.0618;07055 P001.063\
    5;08625 P001.0619;08329 P001.0630;08896 P001.0620;09497 P005.1611;09542 P001.0621;09609 P001.0\
    631;09714 P001.0622;09789 P001.0636;09989 P001.0623;10039 P001.0632;10186 P001.0624"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01019 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-26889) 33554432, degreeTerms% "01019 1;0102\
    9 -1;03957 -1;05475 -1;05180 -1;08329 -1;04223 -1;06371 -1;05835 -1;08896 -1;05975 -1;0960\
    9 -1;08545 -1;10039 -1;06264 -1;09714 -1;08720 -1;10186 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01029 P001.0608;03957 P001.0625;04223 P001.0610;05180 P001.0626;05835 P001.0612;05975 P001.062\
    7;06264 P001.0614;08545 P001.0628;08720 P001.0616;05475 P001.0629;06371 P001.0618;08329 P001.0\
    630;08896 P001.0620;09609 P001.0631;09714 P001.0622;10039 P001.0632;10186 P001.0624"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01019 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1364717) 67108864, degreeTerms% "01019 1;01025 \
    -1;04715 -1;07055 -1;05180 -1;08329 -1;05081 -1;08625 -1;05835 -1;08896 -1;07033 -1;09789 -1;0\
    8545 -1;10039 -1;08240 -1;09989 -1;08720 -1;10186 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01025 P001.0608;04715 P001.0633;05081 P001.0611;05180 P001.0626;05835 P001.0612;07033 P001.063\
    4;08240 P001.0615;08545 P001.0628;08720 P001.0616;07055 P001.0635;08625 P001.0619;08329 P001.0\
    630;08896 P001.0620;09789 P001.0636;09989 P001.0623;10039 P001.0632;10186 P001.0624"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01019 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2292665) 33554432, degreeTerms% "01019 1;01034 \
    -1;03905 -1;06041 -1;04223 -1;06371 -1;05081 -1;08625 -1;05835 -1;08896 -1;05422 -1;09542 -1;0\
    6264 -1;09714 -1;08240 -1;09989 -1;08720 -1;10186 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01034 P001.0608;03905 P001.0609;04223 P001.0610;05081 P001.0611;05835 P001.0612;05422 P001.061\
    3;06264 P001.0614;08240 P001.0615;08720 P001.0616;06041 P001.0617;06371 P001.0618;08625 P001.0\
    619;08896 P001.0620;09542 P001.0621;09714 P001.0622;09989 P001.0623;10186 P001.0624"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01019 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (4435411) 67108864, degreeTerms% "01019 1;01022 -\
    1;04944 -1;09497 -1;05975 -1;09609 -1;07033 -1;09789 -1;08545 -1;10039 -1;05422 -1;09542 -1;06\
    264 -1;09714 -1;08240 -1;09989 -1;08720 -1;10186 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01022 P001.0608;04944 P001.0637;05422 P001.0613;05975 P001.0627;06264 P001.0614;07033 P001.063\
    4;08240 P001.0615;08545 P001.0628;08720 P001.0616;09497 P005.1611;09542 P001.0621;09609 P001.0\
    631;09714 P001.0622;09789 P001.0636;09989 P001.0623;10039 P001.0632;10186 P001.0624"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-88911) 4194304, degreeTerms% "00181 1;00191 -1;\
    00790 -1;01340 -1;01142 -1;02110 -1;01849 -1;02702 -1;02066 -1;03035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00191 P001.0464;00790 P001.0465;01142 P001.0453;01849 P001.0461;02066 P001.0455;01340 P001.046\
    6;02110 P001.0457;02702 P001.0463;03035 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-846751) 67108864, degreeTerms% "00181 1;00182 -\
    1;01046 -1;01340 -1;01870 -1;02110 -1;02527 -1;02702 -1;02642 -1;03035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00182 P001.0464;01046 P001.0468;01870 P001.0456;01340 P001.0466;02110 P001.0457;02527 P001.046\
    2;02642 P001.0458;02702 P001.0463;03035 P001.0459"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (2153603) 16777216, degreeTerms% "00181 1;00201 -\
    1;00768 -1;01142 -1;01870 -1;02110 -1;01310 -1;02066 -1;02642 -1;03035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00201 P001.0464;00768 P001.0452;01142 P001.0453;01310 P001.0454;02066 P001.0455;01870 P001.045\
    6;02110 P001.0457;02642 P001.0458;03035 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (2239817) 33554432, degreeTerms% "00181 1;00185 -\
    1;01019 -1;01849 -1;02527 -1;02702 -1;01310 -1;02066 -1;02642 -1;03035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00185 P001.0464;01019 P001.0460;01310 P001.0454;01849 P001.0461;02066 P001.0455;02527 P001.046\
    2;02642 P001.0458;02702 P001.0463;03035 P001.0459"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01040 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-383649) 67108864, degreeTerms% "01040 1;01047 \
    -1;03912 -1;05447 -1;04230 -1;06287 -1;05089 -1;08257 -1;05842 -1;08749 -1;05988 -1;09570 -1;0\
    6285 -1;09721 -1;08557 -1;09997 -1;08748 -1;10193 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01047 P001.0608;03912 P001.0625;04230 P001.0610;05089 P001.0626;05842 P001.0612;05988 P001.062\
    7;06285 P001.0614;08557 P001.0628;08748 P001.0616;05447 P004.1599;06287 P001.0618;08257 P001.0\
    630;08749 P001.0620;09570 P002.0642;09721 P001.0622;09997 P001.0632;10193 P001.0624"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01040 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3391943) 67108864, degreeTerms% "01040 1;0\
    1041 -1;04966 -1;05447 -1;05990 -1;06287 -1;07022 -1;08257 -1;08558 -1;08749 -1;09499 -1;0\
    9570 -1;09568 -1;09721 -1;09768 -1;09997 -1;09996 -1;10193 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01041 P001.0608;04966 P001.0639;05990 R002.0766;05447 P004.1599;06287 P001.0618;07022 P001.063\
    5;08558 P001.0619;08257 P001.0630;08749 P001.0620;09499 P001.0638;09568 P001.0621;09570 P002.0\
    642;09721 P001.0622;09768 P001.0636;09996 P001.0623;09997 P001.0632;10193 P001.0624"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01040 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3070791) 67108864, degreeTerms% "01040 1;0\
    1048 -1;03911 -1;04230 -1;05990 -1;06287 -1;05088 -1;05842 -1;08558 -1;08749 -1;05443 -1;0\
    6285 -1;09568 -1;09721 -1;08254 -1;08748 -1;09996 -1;10193 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01048 P002.0645;03911 P004.1592;04230 P001.0610;05088 P001.0611;05842 P001.0612;05443 P001.061\
    3;06285 P001.0614;08254 P001.0615;08748 P001.0616;05990 R002.0766;06287 P001.0618;08558 P001.0\
    619;08749 P001.0620;09568 P001.0621;09721 P001.0622;09996 P001.0623;10193 P001.0624"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01040 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-338207) 16777216, degreeTerms% "01040 1;01044 \
    -1;04703 -1;05089 -1;07022 -1;08257 -1;05088 -1;05842 -1;08558 -1;08749 -1;07020 -1;08557 -1;0\
    9768 -1;09997 -1;08254 -1;08748 -1;09996 -1;10193 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01044 P001.0608;04703 P001.0633;05088 P001.0611;05089 P001.0626;05842 P001.0612;07020 P001.063\
    4;08254 P001.0615;08557 P001.0628;08748 P001.0616;07022 P001.0635;08558 P001.0619;08257 P001.0\
    630;08749 P001.0620;09768 P001.0636;09996 P001.0623;09997 P001.0632;10193 P001.0624"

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
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01040 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-32297) 8388608, degreeTerms% "01040 1;0104\
    2 -1;04962 -1;05988 -1;09499 -1;09570 -1;05443 -1;06285 -1;09568 -1;09721 -1;07020 -1;0855\
    7 -1;09768 -1;09997 -1;08254 -1;08748 -1;09996 -1;10193 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01042 P002.0645;04962 P001.0637;05443 P001.0613;05988 P001.0627;06285 P001.0614;07020 P001.063\
    4;08254 P001.0615;08557 P001.0628;08748 P001.0616;09499 P001.0638;09568 P001.0621;09570 P002.0\
    642;09721 P001.0622;09768 P001.0636;09996 P001.0623;09997 P001.0632;10193 P001.0624"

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
  DegreeReuse.fromVerified 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04961 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (44453) 1048576, degreeTerms% "04961 1;0496\
    7 -1;16248 -1;16902 -1;17018 -1;18445 -1;17996 -1;18456 -1;21908 -1;22537 -1;18206 -1;2215\
    6 -1;19029 -1;22722 -1;25626 -1;25754 -1;25997 -1;26560 -1;22040 -1;22167 -1;24693 -1;2577\
    2 -1;22667 -1;22740 -1;26538 -1;26593 -1;27408 -1;27439 -1;27499 -1;27599 -1;27551 -1;2760\
    6 -1;27679 -1;27721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04967 R002.0695;16248 R002.0696;16902 R002.0697;17018 R002.0698;18445 R002.0699;17996 R002.070\
    0;18456 R002.0701;21908 R002.0702;22537 R002.0703;18206 R002.0704;22156 R002.0705;19029 R002.0\
    706;22722 R002.0707;25626 R002.0708;25754 R002.0709;25997 R002.0710;26560 R002.0711;22040 R002\
    .0712;22167 R002.0713;24693 R002.0714;25772 R002.0715;22667 R002.0716;22740 R002.0717;26538 R0\
    02.0718;26593 R002.0719;27408 R002.0720;27439 R002.0721;27499 R002.0722;27599 R002.0723;27551 \
    R002.0724;27606 R002.0725;27679 R002.0726;27721 R002.0727"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04592
end
end
