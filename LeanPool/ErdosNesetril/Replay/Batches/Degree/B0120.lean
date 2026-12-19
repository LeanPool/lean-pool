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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008



public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows07488
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057

public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009

public import LeanPool.ErdosNesetril.Replay.Keys.P014

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0120 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07680


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03104 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1992643) 67108864, degreeTerms% "03104 1;03105 \
    -1;09157 -1;12880 -1;13008 -1;14496 -1;11118 -1;14687 -1;14723 -1;15132 -1;11246 -1;14832 -1;1\
    4873 -1;15203 -1;11789 -1;15457 -1;15486 -1;15637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03105 B07680.0;09157 B07680.1;12880 B07680.2;13008 B07680.3;14496 B07680.4;11118 B07680.5;1468\
    7 B07680.6;14723 B07680.7;15132 B07680.8;11246 B07680.9;14832 B07680.10;14873 B07680.11;15203 \
    B07680.12;11789 B07680.13;15457 B07680.14;15486 B07680.15;15637 B07680.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-53383) 33554432, degreeTerms% "06655 1;0666\
    1 -1;16616 -1;17391 -1;18736 -1;19802 -1;18746 -1;19810 -1;23076 -1;23421 -1;22365 -1;2441\
    2 -1;26316 -1;27196 -1;26346 -1;27208 -1;30668 -1;31195 -1;25246 -1;25489 -1;28786 -1;2950\
    3 -1;28796 -1;29514 -1;31550 -1;31939 -1;32379 -1;32910 -1;33596 -1;34117 -1;33607 -1;3412\
    9 -1;34429 -1;34569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06661 B07680.17;16616 B07680.18;17391 B07680.19;18736 B07680.20;19802 B07680.21;18746 B07680.2\
    2;19810 B07680.23;23076 B07680.24;23421 B07680.25;22365 B07680.26;24412 B07680.27;26316 B07680\
    .28;27196 B07680.29;26346 B07680.30;27208 B07680.31;30668 B07680.32;31195 B07680.33;25246 B076\
    80.34;25489 B07680.35;28786 B07680.36;29503 B07680.37;28796 B07680.38;29514 B07680.39;31550 B0\
    7680.40;31939 B07680.41;32379 B07680.42;32910 B07680.43;33596 B07680.44;34117 B07680.45;33607 \
    B07680.46;34129 B07680.47;34429 B07680.48;34569 B07680.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-792697) 67108864, degreeTerms% "06655 1;06660 -\
    1;17236 -1;17391 -1;19605 -1;19802 -1;19615 -1;19810 -1;23328 -1;23421 -1;24333 -1;24412 -1;27\
    052 -1;27196 -1;27073 -1;27208 -1;31150 -1;31195 -1;25428 -1;25489 -1;29347 -1;29503 -1;29358 \
    -1;29514 -1;31898 -1;31939 -1;32852 -1;32910 -1;34026 -1;34117 -1;34038 -1;34129 -1;34497 -1;3\
    4569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06660 B07680.17;17236 B07680.50;17391 B07680.19;19605 B07680.51;19802 B07680.21;19615 B07680.5\
    2;19810 B07680.23;23328 B07680.53;23421 B07680.25;24333 B07680.54;24412 B07680.27;27052 B07680\
    .55;27196 B07680.29;27073 B07680.56;27208 B07680.31;31150 B07680.57;31195 B07680.33;25428 B076\
    80.58;25489 B07680.35;29347 B07680.59;29503 B07680.37;29358 B07680.60;29514 B07680.39;31898 B0\
    7680.61;31939 B07680.41;32852 B07680.62;32910 B07680.43;34026 B07680.63;34117 B07680.45;34038 \
    B07680.64;34129 B07680.47;34497 B07680.65;34569 B07680.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2943) 67108864, degreeTerms% "06655 1;0665\
    9 -1;18467 -1;18736 -1;19605 -1;19802 -1;22809 -1;23076 -1;23328 -1;23421 -1;26106 -1;2631\
    6 -1;27052 -1;27196 -1;30631 -1;30668 -1;31150 -1;31195 -1;28654 -1;28786 -1;29347 -1;2950\
    3 -1;31516 -1;31550 -1;31898 -1;31939 -1;33518 -1;33596 -1;34026 -1;34117 -1;34391 -1;3442\
    9 -1;34497 -1;34569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06659 B07680.17;18467 B07680.66;18736 B07680.20;19605 B07680.51;19802 B07680.21;22809 B07680.6\
    7;23076 B07680.24;23328 B07680.53;23421 B07680.25;26106 B07680.68;26316 B07680.28;27052 B07680\
    .55;27196 B07680.29;30631 B07680.69;30668 B07680.32;31150 B07680.57;31195 B07680.33;28654 B076\
    80.70;28786 B07680.36;29347 B07680.59;29503 B07680.37;31516 B07680.71;31550 B07680.40;31898 B0\
    7680.61;31939 B07680.41;33518 B07680.72;33596 B07680.44;34026 B07680.63;34117 B07680.45;34391 \
    B07680.73;34429 B07680.48;34497 B07680.65;34569 B07680.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (85981) 4194304, degreeTerms% "06655 1;06658 \
    -1;18476 -1;18746 -1;19615 -1;19810 -1;22809 -1;23076 -1;23328 -1;23421 -1;26125 -1;26346 \
    -1;27073 -1;27208 -1;30631 -1;30668 -1;31150 -1;31195 -1;28664 -1;28796 -1;29358 -1;29514 \
    -1;31516 -1;31550 -1;31898 -1;31939 -1;33529 -1;33607 -1;34038 -1;34129 -1;34391 -1;34429 \
    -1;34497 -1;34569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06658 B07680.17;18476 B07680.74;18746 B07680.22;19615 B07680.52;19810 B07680.23;22809 B07680.6\
    7;23076 B07680.24;23328 B07680.53;23421 B07680.25;26125 B07680.75;26346 B07680.30;27073 B07680\
    .56;27208 B07680.31;30631 B07680.69;30668 B07680.32;31150 B07680.57;31195 B07680.33;28664 B076\
    80.76;28796 B07680.38;29358 B07680.60;29514 B07680.39;31516 B07680.71;31550 B07680.40;31898 B0\
    7680.61;31939 B07680.41;33529 B07680.77;33607 B07680.46;34038 B07680.64;34129 B07680.47;34391 \
    B07680.73;34429 B07680.48;34497 B07680.65;34569 B07680.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-475329) 67108864, degreeTerms% "06655 1;06657 -\
    1;21934 -1;22365 -1;24333 -1;24412 -1;26106 -1;26316 -1;27052 -1;27196 -1;26125 -1;26346 -1;27\
    073 -1;27208 -1;30631 -1;30668 -1;31150 -1;31195 -1;32331 -1;32379 -1;32852 -1;32910 -1;33518 \
    -1;33596 -1;34026 -1;34117 -1;33529 -1;33607 -1;34038 -1;34129 -1;34391 -1;34429 -1;34497 -1;3\
    4569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06657 B07680.17;21934 B07680.78;22365 B07680.26;24333 B07680.54;24412 B07680.27;26106 B07680.6\
    8;26316 B07680.28;27052 B07680.55;27196 B07680.29;26125 B07680.75;26346 B07680.30;27073 B07680\
    .56;27208 B07680.31;30631 B07680.69;30668 B07680.32;31150 B07680.57;31195 B07680.33;32331 B076\
    80.79;32379 B07680.42;32852 B07680.62;32910 B07680.43;33518 B07680.72;33596 B07680.44;34026 B0\
    7680.63;34117 B07680.45;33529 B07680.77;33607 B07680.46;34038 B07680.64;34129 B07680.47;34391 \
    B07680.73;34429 B07680.48;34497 B07680.65;34569 B07680.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-212087) 67108864, degreeTerms% "06655 1;06656 -\
    1;25062 -1;25246 -1;25428 -1;25489 -1;28654 -1;28786 -1;29347 -1;29503 -1;28664 -1;28796 -1;29\
    358 -1;29514 -1;31516 -1;31550 -1;31898 -1;31939 -1;32331 -1;32379 -1;32852 -1;32910 -1;33518 \
    -1;33596 -1;34026 -1;34117 -1;33529 -1;33607 -1;34038 -1;34129 -1;34391 -1;34429 -1;34497 -1;3\
    4569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06656 B07680.17;25062 B07680.80;25246 B07680.34;25428 B07680.58;25489 B07680.35;28654 B07680.7\
    0;28786 B07680.36;29347 B07680.59;29503 B07680.37;28664 B07680.76;28796 B07680.38;29358 B07680\
    .60;29514 B07680.39;31516 B07680.71;31550 B07680.40;31898 B07680.61;31939 B07680.41;32331 B076\
    80.79;32379 B07680.42;32852 B07680.62;32910 B07680.43;33518 B07680.72;33596 B07680.44;34026 B0\
    7680.63;34117 B07680.45;33529 B07680.77;33607 B07680.46;34038 B07680.64;34129 B07680.47;34391 \
    B07680.73;34429 B07680.48;34497 B07680.65;34569 B07680.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03121 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1197329) 33554432, degreeTerms% "03121 1;03125 \
    -1;06667 -1;08077 -1;10424 -2;11493 -2;13838 -1;14338 -1;12886 -1;14506 -1;14708 -2;15151 -2;1\
    5463 -1;15643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03125 B07680.0;06667 B07680.17;08077 B07680.81;10424 B07680.82;11493 B07680.83;10424 B076\
      80.84;11493 B07680.85;13838 B07680.86;14338 B07680.87;12886 B07680.2;14506 B07680.4;1470\
      8 B07680.88;15151 B07680.8;14708 B07680.10;15151 B07680.89;15463 B07680.90;15643 B07680.\
      16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03121 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1929175) 67108864, degreeTerms% "03121 1;03124 \
    -1;06777 -1;08077 -1;10646 -2;11493 -2;13976 -1;14338 -1;13014 -1;14506 -1;14776 -2;15151 -2;1\
    5492 -1;15643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03124 B07680.0;06777 B07680.91;08077 B07680.81;10646 B07680.92;11493 B07680.83;10646 B076\
      80.93;11493 B07680.85;13976 B07680.94;14338 B07680.87;13014 B07680.3;14506 B07680.4;1477\
      6 B07680.7;15151 B07680.8;14776 B07680.95;15151 B07680.89;15492 B07680.15;15643 B07680.1\
      6"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03121 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1216633) 67108864, degreeTerms% "03121 1;03123 \
    -1;08369 -1;10424 -1;10646 -1;11493 -1;11018 -1;13838 -1;13976 -1;14338 -1;11159 -1;14708 -1;1\
    4776 -1;15151 -1;11801 -1;15463 -1;15492 -1;15643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03123 B07680.96;08369 B07680.97;10424 B07680.82;10646 B07680.92;11493 B07680.83;11018 B07680.9\
    8;13838 B07680.86;13976 B07680.94;14338 B07680.87;11159 B07680.5;14708 B07680.88;14776 B07680.\
    7;15151 B07680.8;11801 B07680.13;15463 B07680.90;15492 B07680.15;15643 B07680.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1216633) 67108864, degreeTerms% "03121 1;0\
    3123 -1;08369 -1;10424 -1;10646 -1;11493 -1;11018 -1;13838 -1;13976 -1;14338 -1;11159 -1;1\
    4708 -1;14776 -1;15151 -1;11801 -1;15463 -1;15492 -1;15643 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03121 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1764719) 67108864, degreeTerms% "03121 1;0\
    3122 -1;09170 -1;12886 -1;13014 -1;14506 -1;11159 -2;14708 -2;14776 -2;15151 -2;11801 -1;1\
    5463 -1;15492 -1;15643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03122 B07680.0;09170 B07680.1;12886 B07680.2;13014 B07680.3;14506 B07680.4;11159 B07680.5;1470\
    8 B07680.88;14776 B07680.7;15151 B07680.8;11159 B07680.9;14708 B07680.10;14776 B07680.95;1515\
    1 B07680.89;11801 B07680.13;15463 B07680.90;15492 B07680.15;15643 B07680.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06662 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1841029) 33554432, degreeTerms% "06662 1;0\
    6667 -1;16617 -1;17392 -1;18737 -2;19803 -2;23077 -1;23422 -1;22366 -1;24414 -1;26319 -2;2\
    7199 -2;30669 -1;31196 -1;25247 -1;25490 -1;28787 -2;29504 -2;31551 -1;31940 -1;32380 -1;3\
    2911 -1;33597 -2;34118 -2;34430 -1;34570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06667 B07680.17;16617 B07680.18;17392 B07680.19;18737 B07680.20;19803 B07680.21;18737 B07680.2\
    2;19803 B07680.23;23077 B07680.24;23422 B07680.25;22366 B07680.26;24414 B07680.27;26319 B07680\
    .28;27199 B07680.29;26319 B07680.30;27199 B07680.99;30669 B07680.32;31196 B07680.33;25247 B076\
    80.34;25490 B07680.35;28787 B07680.36;29504 B07680.37;28787 B07680.38;29504 B07680.39;31551 B0\
    7680.40;31940 B07680.41;32380 B07680.42;32911 B07680.43;33597 B07680.44;34118 B07680.45;33597 \
    B07680.46;34118 B07680.47;34430 B07680.48;34570 B07680.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06662 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1327709) 16777216, degreeTerms% "06662 1;0\
    6666 -1;17237 -1;17392 -1;19606 -2;19803 -2;23329 -1;23422 -1;24334 -1;24414 -1;27054 -2;2\
    7199 -2;31151 -1;31196 -1;25429 -1;25490 -1;29348 -2;29504 -2;31899 -1;31940 -1;32853 -1;3\
    2911 -1;34027 -2;34118 -2;34498 -1;34570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06666 B07680.17;17237 B07680.50;17392 B07680.19;19606 B07680.51;19803 B07680.21;19606 B07680.5\
    2;19803 B07680.23;23329 B07680.53;23422 B07680.25;24334 B07680.54;24414 B07680.27;27054 B07680\
    .55;27199 B07680.29;27054 B07680.56;27199 B07680.99;31151 B07680.57;31196 B07680.33;25429 B076\
    80.58;25490 B07680.35;29348 B07680.59;29504 B07680.37;29348 B07680.60;29504 B07680.39;31899 B0\
    7680.61;31940 B07680.41;32853 B07680.62;32911 B07680.43;34027 B07680.63;34118 B07680.45;34027 \
    B07680.64;34118 B07680.47;34498 B07680.65;34570 B07680.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06662 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1340059) 67108864, degreeTerms% "06662 1;0\
    6665 -1;18468 -1;18737 -1;19606 -1;19803 -1;22810 -1;23077 -1;23329 -1;23422 -1;26108 -1;2\
    6319 -1;27054 -1;27199 -1;30632 -1;30669 -1;31151 -1;31196 -1;28655 -1;28787 -1;29348 -1;2\
    9504 -1;31517 -1;31551 -1;31899 -1;31940 -1;33519 -1;33597 -1;34027 -1;34118 -1;34392 -1;3\
    4430 -1;34498 -1;34570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06665 B07680.100;18468 B07680.66;18737 B07680.20;19606 B07680.51;19803 B07680.21;22810 B07680.\
    67;23077 B07680.24;23329 B07680.53;23422 B07680.25;26108 B07680.68;26319 B07680.28;27054 B0768\
    0.55;27199 B07680.29;30632 B07680.69;30669 B07680.32;31151 B07680.57;31196 B07680.33;28655 B07\
    680.70;28787 B07680.36;29348 B07680.59;29504 B07680.37;31517 B07680.71;31551 B07680.40;31899 B\
    07680.61;31940 B07680.41;33519 B07680.72;33597 B07680.44;34027 B07680.63;34118 B07680.45;3439\
    2 B07680.73;34430 B07680.48;34498 B07680.65;34570 B07680.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1340059) 67108864, degreeTerms% "06662 1;0\
    6665 -1;18468 -1;18737 -1;19606 -1;19803 -1;22810 -1;23077 -1;23329 -1;23422 -1;26108 -1;2\
    6319 -1;27054 -1;27199 -1;30632 -1;30669 -1;31151 -1;31196 -1;28655 -1;28787 -1;29348 -1;2\
    9504 -1;31517 -1;31551 -1;31899 -1;31940 -1;33519 -1;33597 -1;34027 -1;34118 -1;34392 -1;3\
    4430 -1;34498 -1;34570 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows07680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07696


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06662 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-8454095) 67108864, degreeTerms% "06662 1;06664 \
    -1;21935 -1;22366 -1;24334 -1;24414 -1;26108 -2;26319 -2;27054 -2;27199 -2;30632 -1;30669 -1;3\
    1151 -1;31196 -1;32332 -1;32380 -1;32853 -1;32911 -1;33519 -2;33597 -2;34027 -2;34118 -2;3439\
    2 -1;34430 -1;34498 -1;34570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06664 B07680.17;21935 B07680.78;22366 B07680.26;24334 B07680.54;24414 B07680.27;26108 B07680.6\
    8;26319 B07680.28;27054 B07680.55;27199 B07680.29;26108 B07680.75;26319 B07680.30;27054 B07680\
    .56;27199 B07680.99;30632 B07680.69;30669 B07680.32;31151 B07680.57;31196 B07680.33;32332 B076\
    80.79;32380 B07680.42;32853 B07680.62;32911 B07680.43;33519 B07680.72;33597 B07680.44;34027 B0\
    7680.63;34118 B07680.45;33519 B07680.77;33597 B07680.46;34027 B07680.64;34118 B07680.47;34392 \
    B07680.73;34430 B07680.48;34498 B07680.65;34570 B07680.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06662 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1535287) 33554432, degreeTerms% "06662 1;06663 \
    -1;25063 -1;25247 -1;25429 -1;25490 -1;28655 -2;28787 -2;29348 -2;29504 -2;31517 -1;31551 -1;3\
    1899 -1;31940 -1;32332 -1;32380 -1;32853 -1;32911 -1;33519 -2;33597 -2;34027 -2;34118 -2;3439\
    2 -1;34430 -1;34498 -1;34570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06663 B07680.17;25063 B07680.80;25247 B07680.34;25429 B07680.58;25490 B07680.35;28655 B07680.7\
    0;28787 B07680.36;29348 B07680.59;29504 B07680.37;28655 B07680.76;28787 B07680.38;29348 B07680\
    .60;29504 B07680.39;31517 B07680.71;31551 B07680.40;31899 B07680.61;31940 B07680.41;32332 B076\
    80.79;32380 B07680.42;32853 B07680.62;32911 B07680.43;33519 B07680.72;33597 B07680.44;34027 B0\
    7680.63;34118 B07680.45;33519 B07680.77;33597 B07680.46;34027 B07680.64;34118 B07680.47;34392 \
    B07680.73;34430 B07680.48;34498 B07680.65;34570 B07680.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03141 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2733685) 67108864, degreeTerms% "03141 1;03146 \
    -1;06674 -1;08084 -1;10431 -1;11499 -1;10487 -1;11544 -1;13852 -1;14344 -1;12842 -1;14501 -1;1\
    4694 -1;15144 -1;14740 -1;15208 -1;15470 -1;15650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03146 B07680.0;06674 B07680.17;08084 B07680.81;10431 B07680.82;11499 B07680.83;10487 B076\
      80.84;11544 B07680.85;13852 B07680.86;14344 B07680.87;12842 B07680.2;14501 B07680.101;14\
      694 B07680.88;15144 B07680.8;14740 B07680.10;15208 B07680.89;15470 B07680.90;15650 B0768\
      0.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03141 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-490569) 16777216, degreeTerms% "03141 1;03145 -\
    1;06784 -1;08084 -1;10653 -1;11499 -1;10716 -1;11544 -1;13983 -1;14344 -1;12976 -1;14501 -1;14\
    762 -1;15144 -1;14866 -1;15208 -1;15501 -1;15650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03145 B07680.0;06784 B07680.91;08084 B07680.81;10653 B07680.92;11499 B07680.83;10716 B076\
      80.93;11544 B07680.85;13983 B07680.94;14344 B07680.87;12976 B07680.3;14501 B07680.101;14\
      762 B07680.7;15144 B07680.8;14866 B07680.11;15208 B07680.89;15501 B07680.15;15650 B07680\
      .16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03141 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-673697) 16777216, degreeTerms% "03141 1;03144 -\
    1;08376 -1;10431 -1;10653 -1;11499 -1;11036 -1;13852 -1;13983 -1;14344 -1;11138 -1;14694 -1;14\
    762 -1;15144 -1;11811 -1;15470 -1;15501 -1;15650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03144 B07680.0;08376 B07680.97;10431 B07680.82;10653 B07680.92;11499 B07680.83;11036 B076\
      80.98;13852 B07680.86;13983 B07680.94;14344 B07680.87;11138 B07680.5;14694 B07680.88;147\
      62 B07680.7;15144 B07680.8;11811 B07680.13;15470 B07680.90;15501 B07680.15;15650 B07680.\
      16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03141 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1764239) 67108864, degreeTerms% "03141 1;03143 \
    -1;08450 -1;10487 -1;10716 -1;11544 -1;11036 -1;13852 -1;13983 -1;14344 -1;11219 -1;14740 -1;1\
    4866 -1;15208 -1;11811 -1;15470 -1;15501 -1;15650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03143 B07680.0;08450 B07680.102;10487 B07680.84;10716 B07680.93;11544 B07680.85;11036 B07680.9\
    8;13852 B07680.86;13983 B07680.94;14344 B07680.87;11219 B07680.9;14740 B07680.10;14866 B07680.\
    11;15208 B07680.89;11811 B07680.13;15470 B07680.90;15501 B07680.15;15650 B07680.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03141 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-425951) 33554432, degreeTerms% "03141 1;03142 -\
    1;09114 -1;12842 -1;12976 -1;14501 -1;11138 -1;14694 -1;14762 -1;15144 -1;11219 -1;14740 -1;14\
    866 -1;15208 -1;11811 -1;15470 -1;15501 -1;15650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03142 B07680.0;09114 B07680.1;12842 B07680.2;12976 B07680.3;14501 B07680.101;11138 B07680.5;14\
    694 B07680.88;14762 B07680.7;15144 B07680.8;11219 B07680.9;14740 B07680.10;14866 B07680.11;152\
    08 B07680.89;11811 B07680.13;15470 B07680.90;15501 B07680.15;15650 B07680.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1808081) 67108864, degreeTerms% "06668 1;06\
    674 -1;16618 -1;17393 -1;18738 -1;19804 -1;18747 -1;19812 -1;23079 -1;23423 -1;22358 -1;24\
    413 -1;26317 -1;27198 -1;26329 -1;27209 -1;30670 -1;31197 -1;25248 -1;25492 -1;28789 -1;29\
    506 -1;28798 -1;29516 -1;31552 -1;31941 -1;32381 -1;32912 -1;33598 -1;34119 -1;33608 -1;34\
    130 -1;34431 -1;34571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06674 B07680.17;16618 B07680.18;17393 B07680.19;18738 B07680.20;19804 B07680.21;18747 B07680.2\
    2;19812 B07680.23;23079 B07680.24;23423 B07680.25;22358 B07680.26;24413 B07680.103;26317 B0768\
    0.28;27198 B07680.29;26329 B07680.30;27209 B07680.99;30670 B07680.32;31197 B07680.33;25248 B07\
    680.34;25492 B07680.35;28789 B07680.36;29506 B07680.37;28798 B07680.38;29516 B07680.39;31552 B\
    07680.40;31941 B07680.41;32381 B07680.42;32912 B07680.43;33598 B07680.44;34119 B07680.45;3360\
    8 B07680.46;34130 B07680.47;34431 B07680.48;34571 B07680.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-513543) 8388608, degreeTerms% "06668 1;0667\
    3 -1;17238 -1;17393 -1;19607 -1;19804 -1;19616 -1;19812 -1;23330 -1;23423 -1;24326 -1;2441\
    3 -1;27053 -1;27198 -1;27064 -1;27209 -1;31152 -1;31197 -1;25431 -1;25492 -1;29350 -1;2950\
    6 -1;29360 -1;29516 -1;31900 -1;31941 -1;32854 -1;32912 -1;34028 -1;34119 -1;34039 -1;3413\
    0 -1;34499 -1;34571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06673 B07680.17;17238 B07680.50;17393 B07680.19;19607 B07680.51;19804 B07680.21;19616 B07680.5\
    2;19812 B07680.23;23330 B07680.53;23423 B07680.25;24326 B07680.54;24413 B07680.103;27053 B0768\
    0.55;27198 B07680.29;27064 B07680.56;27209 B07680.99;31152 B07680.57;31197 B07680.33;25431 B07\
    680.58;25492 B07680.35;29350 B07680.59;29506 B07680.37;29360 B07680.60;29516 B07680.39;31900 B\
    07680.104;31941 B07680.41;32854 B07680.62;32912 B07680.43;34028 B07680.63;34119 B07680.45;3403\
    9 B07680.64;34130 B07680.47;34499 B07680.65;34571 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-536353) 33554432, degreeTerms% "06668 1;06672 -\
    1;18469 -1;18738 -1;19607 -1;19804 -1;22811 -1;23079 -1;23330 -1;23423 -1;26107 -1;26317 -1;27\
    053 -1;27198 -1;30633 -1;30670 -1;31152 -1;31197 -1;28657 -1;28789 -1;29350 -1;29506 -1;31518 \
    -1;31552 -1;31900 -1;31941 -1;33520 -1;33598 -1;34028 -1;34119 -1;34393 -1;34431 -1;34499 -1;3\
    4571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06672 B07680.17;18469 B07680.66;18738 B07680.20;19607 B07680.51;19804 B07680.21;22811 B07680.6\
    7;23079 B07680.24;23330 B07680.53;23423 B07680.25;26107 B07680.68;26317 B07680.28;27053 B07680\
    .55;27198 B07680.29;30633 B07680.69;30670 B07680.32;31152 B07680.57;31197 B07680.33;28657 B076\
    80.70;28789 B07680.36;29350 B07680.59;29506 B07680.37;31518 B07680.105;31552 B07680.40;31900 B\
    07680.104;31941 B07680.41;33520 B07680.72;33598 B07680.44;34028 B07680.63;34119 B07680.45;3439\
    3 B07680.73;34431 B07680.48;34499 B07680.65;34571 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2198803) 67108864, degreeTerms% "06668 1;0\
    6671 -1;18477 -1;18747 -1;19616 -1;19812 -1;22811 -1;23079 -1;23330 -1;23423 -1;26117 -1;2\
    6329 -1;27064 -1;27209 -1;30633 -1;30670 -1;31152 -1;31197 -1;28666 -1;28798 -1;29360 -1;2\
    9516 -1;31518 -1;31552 -1;31900 -1;31941 -1;33530 -1;33608 -1;34039 -1;34130 -1;34393 -1;3\
    4431 -1;34499 -1;34571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06671 B07680.17;18477 B07680.74;18747 B07680.22;19616 B07680.52;19812 B07680.23;22811 B07680.6\
    7;23079 B07680.24;23330 B07680.53;23423 B07680.25;26117 B07680.75;26329 B07680.30;27064 B07680\
    .56;27209 B07680.99;30633 B07680.69;30670 B07680.32;31152 B07680.57;31197 B07680.33;28666 B076\
    80.76;28798 B07680.38;29360 B07680.60;29516 B07680.39;31518 B07680.105;31552 B07680.40;31900 B\
    07680.104;31941 B07680.41;33530 B07680.77;33608 B07680.46;34039 B07680.64;34130 B07680.47;3439\
    3 B07680.73;34431 B07680.48;34499 B07680.65;34571 B07680.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4910825) 67108864, degreeTerms% "06668 1;0\
    6670 -1;21928 -1;22358 -1;24326 -1;24413 -1;26107 -1;26317 -1;27053 -1;27198 -1;26117 -1;2\
    6329 -1;27064 -1;27209 -1;30633 -1;30670 -1;31152 -1;31197 -1;32333 -1;32381 -1;32854 -1;3\
    2912 -1;33520 -1;33598 -1;34028 -1;34119 -1;33530 -1;33608 -1;34039 -1;34130 -1;34393 -1;3\
    4431 -1;34499 -1;34571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06670 B07680.17;21928 B07680.78;22358 B07680.26;24326 B07680.54;24413 B07680.103;26107 B07680.\
    68;26317 B07680.28;27053 B07680.55;27198 B07680.29;26117 B07680.75;26329 B07680.30;27064 B0768\
    0.56;27209 B07680.99;30633 B07680.69;30670 B07680.32;31152 B07680.57;31197 B07680.33;32333 B07\
    680.79;32381 B07680.42;32854 B07680.62;32912 B07680.43;33520 B07680.72;33598 B07680.44;34028 B\
    07680.63;34119 B07680.45;33530 B07680.77;33608 B07680.46;34039 B07680.64;34130 B07680.47;3439\
    3 B07680.73;34431 B07680.48;34499 B07680.65;34571 B07680.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-418415) 8388608, degreeTerms% "06668 1;06669 -\
    1;25064 -1;25248 -1;25431 -1;25492 -1;28657 -1;28789 -1;29350 -1;29506 -1;28666 -1;28798 -1;29\
    360 -1;29516 -1;31518 -1;31552 -1;31900 -1;31941 -1;32333 -1;32381 -1;32854 -1;32912 -1;33520 \
    -1;33598 -1;34028 -1;34119 -1;33530 -1;33608 -1;34039 -1;34130 -1;34393 -1;34431 -1;34499 -1;3\
    4571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06669 B07680.17;25064 B07680.80;25248 B07680.34;25431 B07680.58;25492 B07680.35;28657 B07680.7\
    0;28789 B07680.36;29350 B07680.59;29506 B07680.37;28666 B07680.76;28798 B07680.38;29360 B07680\
    .60;29516 B07680.39;31518 B07680.105;31552 B07680.40;31900 B07680.104;31941 B07680.41;32333 B0\
    7680.79;32381 B07680.42;32854 B07680.62;32912 B07680.43;33520 B07680.72;33598 B07680.44;34028 \
    B07680.63;34119 B07680.45;33530 B07680.77;33608 B07680.46;34039 B07680.64;34130 B07680.47;3439\
    3 B07680.73;34431 B07680.48;34499 B07680.65;34571 B07680.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (25587) 33554432, degreeTerms% "06675 1;0668\
    1 -1;16619 -1;17394 -1;18740 -1;19805 -1;18749 -1;19813 -1;23080 -1;23424 -1;22368 -1;2441\
    5 -1;26320 -1;27200 -1;26347 -1;27210 -1;30671 -1;31198 -1;25239 -1;25491 -1;28788 -1;2950\
    5 -1;28797 -1;29515 -1;31553 -1;31942 -1;32382 -1;32913 -1;33599 -1;34120 -1;33609 -1;3413\
    1 -1;34432 -1;34572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06681 B07680.17;16619 B07680.18;17394 B07680.19;18740 B07680.20;19805 B07680.21;18749 B07680.2\
    2;19813 B07680.23;23080 B07680.24;23424 B07680.25;22368 B07680.26;24415 B07680.27;26320 B07680\
    .28;27200 B07680.29;26347 B07680.30;27210 B07680.31;30671 B07680.32;31198 B07680.33;25239 B076\
    80.34;25491 B07680.35;28788 B07680.36;29505 B07680.37;28797 B07680.38;29515 B07680.39;31553 B0\
    7680.40;31942 B07680.41;32382 B07680.42;32913 B07680.43;33599 B07680.44;34120 B07680.45;33609 \
    B07680.46;34131 B07680.47;34432 B07680.48;34572 B07680.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (48529) 8388608, degreeTerms% "06675 1;0668\
    0 -1;17239 -1;17394 -1;19608 -1;19805 -1;19617 -1;19813 -1;23331 -1;23424 -1;24335 -1;2441\
    5 -1;27055 -1;27200 -1;27074 -1;27210 -1;31153 -1;31198 -1;25430 -1;25491 -1;29349 -1;2950\
    5 -1;29359 -1;29515 -1;31900 -1;31942 -1;32855 -1;32913 -1;34029 -1;34120 -1;34040 -1;3413\
    1 -1;34500 -1;34572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06680 B07680.17;17239 B07680.50;17394 B07680.19;19608 B07680.51;19805 B07680.21;19617 B07680.5\
    2;19813 B07680.23;23331 B07680.53;23424 B07680.25;24335 B07680.54;24415 B07680.27;27055 B07680\
    .55;27200 B07680.29;27074 B07680.56;27210 B07680.31;31153 B07680.57;31198 B07680.33;25430 B076\
    80.58;25491 B07680.35;29349 B07680.59;29505 B07680.37;29359 B07680.60;29515 B07680.39;31900 B0\
    7680.61;31942 B07680.41;32855 B07680.62;32913 B07680.43;34029 B07680.63;34120 B07680.45;34040 \
    B07680.64;34131 B07680.47;34500 B07680.65;34572 B07680.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (2122559) 67108864, degreeTerms% "06675 1;06\
    679 -1;18470 -1;18740 -1;19608 -1;19805 -1;22812 -1;23080 -1;23331 -1;23424 -1;26109 -1;26\
    320 -1;27055 -1;27200 -1;30634 -1;30671 -1;31153 -1;31198 -1;28656 -1;28788 -1;29349 -1;29\
    505 -1;31518 -1;31553 -1;31900 -1;31942 -1;33521 -1;33599 -1;34029 -1;34120 -1;34394 -1;34\
    432 -1;34500 -1;34572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06679 B07680.17;18470 B07680.66;18740 B07680.20;19608 B07680.51;19805 B07680.21;22812 B07680.6\
    7;23080 B07680.24;23331 B07680.53;23424 B07680.25;26109 B07680.68;26320 B07680.28;27055 B07680\
    .55;27200 B07680.29;30634 B07680.69;30671 B07680.32;31153 B07680.57;31198 B07680.33;28656 B076\
    80.70;28788 B07680.36;29349 B07680.59;29505 B07680.37;31518 B07680.71;31553 B07680.40;31900 B0\
    7680.61;31942 B07680.41;33521 B07680.72;33599 B07680.44;34029 B07680.63;34120 B07680.45;34394 \
    B07680.73;34432 B07680.48;34500 B07680.65;34572 B07680.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07712


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (110265) 33554432, degreeTerms% "06675 1;0667\
    8 -1;18478 -1;18749 -1;19617 -1;19813 -1;22812 -1;23080 -1;23331 -1;23424 -1;26126 -1;2634\
    7 -1;27074 -1;27210 -1;30634 -1;30671 -1;31153 -1;31198 -1;28665 -1;28797 -1;29359 -1;2951\
    5 -1;31518 -1;31553 -1;31900 -1;31942 -1;33531 -1;33609 -1;34040 -1;34131 -1;34394 -1;3443\
    2 -1;34500 -1;34572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06678 B07680.17;18478 B07680.74;18749 B07680.22;19617 B07680.52;19813 B07680.23;22812 B07680.6\
    7;23080 B07680.24;23331 B07680.53;23424 B07680.25;26126 B07680.75;26347 B07680.30;27074 B07680\
    .56;27210 B07680.31;30634 B07680.69;30671 B07680.32;31153 B07680.57;31198 B07680.33;28665 B076\
    80.76;28797 B07680.38;29359 B07680.60;29515 B07680.39;31518 B07680.71;31553 B07680.40;31900 B0\
    7680.61;31942 B07680.41;33531 B07680.77;33609 B07680.46;34040 B07680.64;34131 B07680.47;34394 \
    B07680.73;34432 B07680.48;34500 B07680.65;34572 B07680.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (340925) 67108864, degreeTerms% "06675 1;0667\
    7 -1;21936 -1;22368 -1;24335 -1;24415 -1;26109 -1;26320 -1;27055 -1;27200 -1;26126 -1;2634\
    7 -1;27074 -1;27210 -1;30634 -1;30671 -1;31153 -1;31198 -1;32334 -1;32382 -1;32855 -1;3291\
    3 -1;33521 -1;33599 -1;34029 -1;34120 -1;33531 -1;33609 -1;34040 -1;34131 -1;34394 -1;3443\
    2 -1;34500 -1;34572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06677 B07680.17;21936 B07680.78;22368 B07680.26;24335 B07680.54;24415 B07680.27;26109 B07680.6\
    8;26320 B07680.28;27055 B07680.55;27200 B07680.29;26126 B07680.75;26347 B07680.30;27074 B07680\
    .56;27210 B07680.31;30634 B07680.69;30671 B07680.32;31153 B07680.57;31198 B07680.33;32334 B076\
    80.79;32382 B07680.42;32855 B07680.62;32913 B07680.43;33521 B07680.72;33599 B07680.44;34029 B0\
    7680.63;34120 B07680.45;33531 B07680.77;33609 B07680.46;34040 B07680.64;34131 B07680.47;34394 \
    B07680.73;34432 B07680.48;34500 B07680.65;34572 B07680.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1005767) 33554432, degreeTerms% "06675 1;06676 -\
    1;25056 -1;25239 -1;25430 -1;25491 -1;28656 -1;28788 -1;29349 -1;29505 -1;28665 -1;28797 -1;29\
    359 -1;29515 -1;31518 -1;31553 -1;31900 -1;31942 -1;32334 -1;32382 -1;32855 -1;32913 -1;33521 \
    -1;33599 -1;34029 -1;34120 -1;33531 -1;33609 -1;34040 -1;34131 -1;34394 -1;34432 -1;34500 -1;3\
    4572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06676 B07680.17;25056 B07680.80;25239 B07680.34;25430 B07680.58;25491 B07680.35;28656 B07680.7\
    0;28788 B07680.36;29349 B07680.59;29505 B07680.37;28665 B07680.76;28797 B07680.38;29359 B07680\
    .60;29515 B07680.39;31518 B07680.71;31553 B07680.40;31900 B07680.61;31942 B07680.41;32334 B076\
    80.79;32382 B07680.42;32855 B07680.62;32913 B07680.43;33521 B07680.72;33599 B07680.44;34029 B0\
    7680.63;34120 B07680.45;33531 B07680.77;33609 B07680.46;34040 B07680.64;34131 B07680.47;34394 \
    B07680.73;34432 B07680.48;34500 B07680.65;34572 B07680.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03157 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-703763) 67108864, degreeTerms% "03157 1;03161 -\
    1;06688 -1;08089 -1;10445 -1;11504 -1;10522 -1;11550 -1;13859 -1;14349 -1;12914 -1;14511 -1;14\
    693 -1;15157 -1;14850 -1;15214 -1;15467 -1;15656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03161 B07680.0;06688 B07680.91;08089 B07680.81;10445 B07680.92;11504 B07680.83;10522 B076\
      80.93;11550 B07680.85;13859 B07680.94;14349 B07680.87;12914 B07680.3;14511 B07680.4;1469\
      3 B07680.7;15157 B07680.8;14850 B07680.11;15214 B07680.12;15467 B07680.15;15656 B07680.1\
      6"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03157 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-735973) 67108864, degreeTerms% "03157 1;03162 -\
    1;06687 -1;08089 -1;10443 -1;11504 -1;10520 -1;11550 -1;13858 -1;14349 -1;12912 -1;14511 -1;14\
    691 -1;15157 -1;14848 -1;15214 -1;15465 -1;15656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03162 B07680.0;06687 B07680.17;08089 B07680.81;10443 B07680.82;11504 B07680.83;10520 B076\
      80.84;11550 B07680.85;13858 B07680.86;14349 B07680.87;12912 B07680.2;14511 B07680.4;1469\
      1 B07680.6;15157 B07680.8;14848 B07680.10;15214 B07680.12;15465 B07680.14;15656 B07680.1\
      6"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03157 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-250379) 16777216, degreeTerms% "03157 1;03160 -\
    1;08348 -1;10445 -1;10443 -1;11504 -1;11004 -1;13859 -1;13858 -1;14349 -1;11124 -1;14693 -1;14\
    691 -1;15157 -1;11795 -1;15467 -1;15465 -1;15656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03160 B07680.0;08348 B07680.97;10443 B07680.82;10445 B07680.92;11504 B07680.83;11004 B076\
      80.98;13858 B07680.86;13859 B07680.94;14349 B07680.87;11124 B07680.5;14691 B07680.6;1469\
      3 B07680.7;15157 B07680.8;11795 B07680.13;15465 B07680.14;15467 B07680.15;15656 B07680.1\
      6"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03157 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1162339) 67108864, degreeTerms% "03157 1;03159 \
    -1;08456 -1;10522 -1;10520 -1;11550 -1;11004 -1;13859 -1;13858 -1;14349 -1;11252 -1;14850 -1;1\
    4848 -1;15214 -1;11795 -1;15467 -1;15465 -1;15656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03159 B07680.0;08456 B07680.102;10520 B07680.84;10522 B07680.93;11550 B07680.85;11004 B07680.9\
    8;13858 B07680.86;13859 B07680.94;14349 B07680.87;11252 B07680.9;14848 B07680.10;14850 B07680.\
    11;15214 B07680.12;11795 B07680.13;15465 B07680.14;15467 B07680.15;15656 B07680.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03157 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-911167) 67108864, degreeTerms% "03157 1;03158 -\
    1;09163 -1;12914 -1;12912 -1;14511 -1;11124 -1;14693 -1;14691 -1;15157 -1;11252 -1;14850 -1;14\
    848 -1;15214 -1;11795 -1;15467 -1;15465 -1;15656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03158 B07680.0;09163 B07680.1;12912 B07680.2;12914 B07680.3;14511 B07680.4;11124 B07680.5;1469\
    1 B07680.6;14693 B07680.7;15157 B07680.8;11252 B07680.9;14848 B07680.10;14850 B07680.11;15214 \
    B07680.12;11795 B07680.13;15465 B07680.14;15467 B07680.15;15656 B07680.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (578619) 33554432, degreeTerms% "06682 1;0668\
    8 -1;16620 -1;17395 -1;18741 -1;19806 -1;18753 -1;19815 -1;23081 -1;23425 -1;22371 -1;2441\
    6 -1;26321 -1;27201 -1;26352 -1;27213 -1;30675 -1;31203 -1;25249 -1;25494 -1;28790 -1;2950\
    8 -1;28800 -1;29519 -1;31557 -1;31947 -1;32385 -1;32917 -1;33603 -1;34125 -1;33614 -1;3413\
    7 -1;34437 -1;34573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06688 B07680.17;16620 B07680.18;17395 B07680.19;18741 B07680.20;19806 B07680.21;18753 B07680.2\
    2;19815 B07680.23;23081 B07680.24;23425 B07680.25;22371 B07680.26;24416 B07680.27;26321 B07680\
    .28;27201 B07680.29;26352 B07680.30;27213 B07680.31;30675 B07680.32;31203 B07680.33;25249 B076\
    80.34;25494 B07680.35;28790 B07680.36;29508 B07680.37;28800 B07680.38;29519 B07680.39;31557 B0\
    7680.40;31947 B07680.41;32385 B07680.42;32917 B07680.43;33603 B07680.44;34125 B07680.45;33614 \
    B07680.46;34137 B07680.47;34437 B07680.48;34573 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3234329) 67108864, degreeTerms% "06682 1;06\
    687 -1;17240 -1;17395 -1;19609 -1;19806 -1;19619 -1;19815 -1;23332 -1;23425 -1;24337 -1;24\
    416 -1;27056 -1;27201 -1;27078 -1;27213 -1;31155 -1;31203 -1;25433 -1;25494 -1;29352 -1;29\
    508 -1;29363 -1;29519 -1;31902 -1;31947 -1;32859 -1;32917 -1;34034 -1;34125 -1;34046 -1;34\
    137 -1;34501 -1;34573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06687 B07680.17;17240 B07680.50;17395 B07680.19;19609 B07680.51;19806 B07680.21;19619 B07680.5\
    2;19815 B07680.23;23332 B07680.53;23425 B07680.25;24337 B07680.54;24416 B07680.27;27056 B07680\
    .55;27201 B07680.29;27078 B07680.56;27213 B07680.31;31155 B07680.57;31203 B07680.33;25433 B076\
    80.58;25494 B07680.35;29352 B07680.59;29508 B07680.37;29363 B07680.60;29519 B07680.39;31902 B0\
    7680.61;31947 B07680.41;32859 B07680.62;32917 B07680.43;34034 B07680.63;34125 B07680.45;34046 \
    B07680.64;34137 B07680.47;34501 B07680.65;34573 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-12667) 16777216, degreeTerms% "06682 1;06686 -\
    1;18471 -1;18741 -1;19609 -1;19806 -1;22813 -1;23081 -1;23332 -1;23425 -1;26110 -1;26321 -1;27\
    056 -1;27201 -1;30635 -1;30675 -1;31155 -1;31203 -1;28658 -1;28790 -1;29352 -1;29508 -1;31519 \
    -1;31557 -1;31902 -1;31947 -1;33525 -1;33603 -1;34034 -1;34125 -1;34399 -1;34437 -1;34501 -1;3\
    4573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06686 B07680.17;18471 B07680.66;18741 B07680.20;19609 B07680.51;19806 B07680.21;22813 B07680.6\
    7;23081 B07680.24;23332 B07680.53;23425 B07680.25;26110 B07680.68;26321 B07680.28;27056 B07680\
    .55;27201 B07680.29;30635 B07680.69;30675 B07680.32;31155 B07680.57;31203 B07680.33;28658 B076\
    80.70;28790 B07680.36;29352 B07680.59;29508 B07680.37;31519 B07680.71;31557 B07680.40;31902 B0\
    7680.61;31947 B07680.41;33525 B07680.72;33603 B07680.44;34034 B07680.63;34125 B07680.45;34399 \
    B07680.73;34437 B07680.48;34501 B07680.65;34573 B07680.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-865857) 67108864, degreeTerms% "06682 1;06\
    685 -1;18482 -1;18753 -1;19619 -1;19815 -1;22813 -1;23081 -1;23332 -1;23425 -1;26131 -1;26\
    352 -1;27078 -1;27213 -1;30635 -1;30675 -1;31155 -1;31203 -1;28668 -1;28800 -1;29363 -1;29\
    519 -1;31519 -1;31557 -1;31902 -1;31947 -1;33536 -1;33614 -1;34046 -1;34137 -1;34399 -1;34\
    437 -1;34501 -1;34573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06685 B07680.17;18482 B07680.74;18753 B07680.22;19619 B07680.52;19815 B07680.23;22813 B07680.6\
    7;23081 B07680.24;23332 B07680.53;23425 B07680.25;26131 B07680.75;26352 B07680.30;27078 B07680\
    .56;27213 B07680.31;30635 B07680.69;30675 B07680.32;31155 B07680.57;31203 B07680.33;28668 B076\
    80.76;28800 B07680.38;29363 B07680.60;29519 B07680.39;31519 B07680.71;31557 B07680.40;31902 B0\
    7680.61;31947 B07680.41;33536 B07680.77;33614 B07680.46;34046 B07680.64;34137 B07680.47;34399 \
    B07680.73;34437 B07680.48;34501 B07680.65;34573 B07680.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-768355) 67108864, degreeTerms% "06682 1;06\
    684 -1;21939 -1;22371 -1;24337 -1;24416 -1;26110 -1;26321 -1;27056 -1;27201 -1;26131 -1;26\
    352 -1;27078 -1;27213 -1;30635 -1;30675 -1;31155 -1;31203 -1;32337 -1;32385 -1;32859 -1;32\
    917 -1;33525 -1;33603 -1;34034 -1;34125 -1;33536 -1;33614 -1;34046 -1;34137 -1;34399 -1;34\
    437 -1;34501 -1;34573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06684 B07680.17;21939 B07680.78;22371 B07680.26;24337 B07680.54;24416 B07680.27;26110 B07680.6\
    8;26321 B07680.28;27056 B07680.55;27201 B07680.29;26131 B07680.75;26352 B07680.30;27078 B07680\
    .56;27213 B07680.31;30635 B07680.69;30675 B07680.32;31155 B07680.57;31203 B07680.33;32337 B076\
    80.79;32385 B07680.42;32859 B07680.62;32917 B07680.43;33525 B07680.72;33603 B07680.44;34034 B0\
    7680.63;34125 B07680.45;33536 B07680.77;33614 B07680.46;34046 B07680.64;34137 B07680.47;34399 \
    B07680.73;34437 B07680.48;34501 B07680.65;34573 B07680.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-906791) 33554432, degreeTerms% "06682 1;06\
    683 -1;25065 -1;25249 -1;25433 -1;25494 -1;28658 -1;28790 -1;29352 -1;29508 -1;28668 -1;28\
    800 -1;29363 -1;29519 -1;31519 -1;31557 -1;31902 -1;31947 -1;32337 -1;32385 -1;32859 -1;32\
    917 -1;33525 -1;33603 -1;34034 -1;34125 -1;33536 -1;33614 -1;34046 -1;34137 -1;34399 -1;34\
    437 -1;34501 -1;34573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06683 B07680.17;25065 B07680.80;25249 B07680.34;25433 B07680.58;25494 B07680.35;28658 B07680.7\
    0;28790 B07680.36;29352 B07680.59;29508 B07680.37;28668 B07680.76;28800 B07680.38;29363 B07680\
    .60;29519 B07680.39;31519 B07680.71;31557 B07680.40;31902 B07680.61;31947 B07680.41;32337 B076\
    80.79;32385 B07680.42;32859 B07680.62;32917 B07680.43;33525 B07680.72;33603 B07680.44;34034 B0\
    7680.63;34125 B07680.45;33536 B07680.77;33614 B07680.46;34046 B07680.64;34137 B07680.47;34399 \
    B07680.73;34437 B07680.48;34501 B07680.65;34573 B07680.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03170 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2048155) 67108864, degreeTerms% "03170 1;0\
    3174 -1;06695 -1;08093 -1;10466 -1;11511 -1;10501 -1;11510 -1;13866 -1;14354 -1;12921 -1;1\
    4519 -1;14719 -1;15175 -1;14750 -1;15174 -1;15477 -1;15661 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03174 B07680.0;06695 B07680.106;08093 B07680.81;10501 B07680.92;11510 B07680.83;10466 B07680.9\
    3;11511 B07680.107;13866 B07680.108;14354 B07680.87;12921 B07680.109;14519 B07680.4;14750 B076\
    80.7;15174 B07680.8;14719 B07680.11;15175 B07680.110;15477 B07680.111;15661 B07680.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03170 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1751693) 67108864, degreeTerms% "03170 1;0\
    3175 -1;06694 -1;08093 -1;10499 -1;11511 -1;10464 -1;11510 -1;13865 -1;14354 -1;12919 -1;1\
    4519 -1;14748 -1;15175 -1;14717 -1;15174 -1;15475 -1;15661 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03175 B07680.0;06694 B07680.17;08093 B07680.81;10464 B07680.82;11510 B07680.83;10499 B076\
      80.84;11511 B07680.107;13865 B07680.86;14354 B07680.87;12919 B07680.2;14519 B07680.4;147\
      17 B07680.88;15174 B07680.8;14748 B07680.112;15175 B07680.110;15475 B07680.14;15661 B076\
      80.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07728


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03170 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1666473) 33554432, degreeTerms% "03170 1;03172 \
    -1;08383 -1;10466 -1;10499 -1;11511 -1;11023 -1;13866 -1;13865 -1;14354 -1;11166 -1;14719 -1;1\
    4748 -1;15175 -1;11806 -1;15477 -1;15475 -1;15661 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03172 B07680.0;08383 B07680.113;10499 B07680.84;10466 B07680.93;11511 B07680.107;11023 B07680.\
    98;13865 B07680.86;13866 B07680.108;14354 B07680.87;11166 B07680.114;14748 B07680.112;14719 B0\
    7680.11;15175 B07680.110;11806 B07680.13;15475 B07680.14;15477 B07680.111;15661 B07680.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03170 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-675269) 67108864, degreeTerms% "03170 1;03173 -\
    1;08382 -1;10501 -1;10464 -1;11510 -1;11023 -1;13866 -1;13865 -1;14354 -1;11165 -1;14750 -1;14\
    717 -1;15174 -1;11806 -1;15477 -1;15475 -1;15661 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03173 B07680.0;08382 B07680.97;10464 B07680.82;10501 B07680.92;11510 B07680.83;11023 B076\
      80.98;13865 B07680.86;13866 B07680.108;14354 B07680.87;11165 B07680.5;14717 B07680.88;14\
      750 B07680.7;15174 B07680.8;11806 B07680.13;15475 B07680.14;15477 B07680.111;15661 B0768\
      0.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03170 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1081987) 67108864, degreeTerms% "03170 1;03171 \
    -1;09175 -1;12921 -1;12919 -1;14519 -1;11166 -1;14719 -1;14748 -1;15175 -1;11165 -1;14750 -1;1\
    4717 -1;15174 -1;11806 -1;15477 -1;15475 -1;15661 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03171 B07680.0;09175 B07680.1;12919 B07680.2;12921 B07680.109;14519 B07680.4;11165 B07680.5;14\
    717 B07680.88;14750 B07680.7;15174 B07680.8;11166 B07680.114;14748 B07680.112;14719 B07680.11;\
    15175 B07680.110;11806 B07680.13;15475 B07680.14;15477 B07680.111;15661 B07680.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-671573) 33554432, degreeTerms% "06689 1;06695 -\
    1;16621 -1;17396 -1;18744 -1;19807 -1;18750 -1;19814 -1;23082 -1;23426 -1;22372 -1;24418 -1;26\
    325 -1;27204 -1;26348 -1;27212 -1;30676 -1;31204 -1;25250 -1;25495 -1;28791 -1;29509 -1;28799 \
    -1;29518 -1;31558 -1;31948 -1;32386 -1;32918 -1;33604 -1;34126 -1;33613 -1;34136 -1;34438 -1;3\
    4574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06695 B07680.17;16621 B07680.18;17396 B07680.19;18744 B07680.20;19807 B07680.21;18750 B07680.2\
    2;19814 B07680.23;23082 B07680.24;23426 B07680.25;22372 B07680.26;24418 B07680.27;26325 B07680\
    .28;27204 B07680.29;26348 B07680.30;27212 B07680.31;30676 B07680.32;31204 B07680.33;25250 B076\
    80.34;25495 B07680.35;28791 B07680.36;29509 B07680.37;28799 B07680.38;29518 B07680.39;31558 B0\
    7680.40;31948 B07680.41;32386 B07680.42;32918 B07680.43;33604 B07680.44;34126 B07680.45;33613 \
    B07680.46;34136 B07680.47;34438 B07680.48;34574 B07680.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1915791) 67108864, degreeTerms% "06689 1;06\
    694 -1;17241 -1;17396 -1;19610 -1;19807 -1;19618 -1;19814 -1;23333 -1;23426 -1;24338 -1;24\
    418 -1;27059 -1;27204 -1;27075 -1;27212 -1;31156 -1;31204 -1;25434 -1;25495 -1;29353 -1;29\
    509 -1;29362 -1;29518 -1;31903 -1;31948 -1;32860 -1;32918 -1;34035 -1;34126 -1;34045 -1;34\
    136 -1;34502 -1;34574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06694 B07680.17;17241 B07680.50;17396 B07680.19;19610 B07680.51;19807 B07680.21;19618 B07680.5\
    2;19814 B07680.23;23333 B07680.53;23426 B07680.25;24338 B07680.54;24418 B07680.27;27059 B07680\
    .55;27204 B07680.29;27075 B07680.56;27212 B07680.31;31156 B07680.57;31204 B07680.33;25434 B076\
    80.58;25495 B07680.35;29353 B07680.59;29509 B07680.37;29362 B07680.60;29518 B07680.39;31903 B0\
    7680.61;31948 B07680.41;32860 B07680.62;32918 B07680.43;34035 B07680.63;34126 B07680.45;34045 \
    B07680.64;34136 B07680.47;34502 B07680.65;34574 B07680.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-142095) 67108864, degreeTerms% "06689 1;06693 -\
    1;18474 -1;18744 -1;19610 -1;19807 -1;22814 -1;23082 -1;23333 -1;23426 -1;26114 -1;26325 -1;27\
    059 -1;27204 -1;30636 -1;30676 -1;31156 -1;31204 -1;28659 -1;28791 -1;29353 -1;29509 -1;31520 \
    -1;31558 -1;31903 -1;31948 -1;33526 -1;33604 -1;34035 -1;34126 -1;34400 -1;34438 -1;34502 -1;3\
    4574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06693 B07680.17;18474 B07680.66;18744 B07680.20;19610 B07680.51;19807 B07680.21;22814 B07680.6\
    7;23082 B07680.24;23333 B07680.53;23426 B07680.25;26114 B07680.68;26325 B07680.28;27059 B07680\
    .55;27204 B07680.29;30636 B07680.69;30676 B07680.32;31156 B07680.57;31204 B07680.33;28659 B076\
    80.70;28791 B07680.36;29353 B07680.59;29509 B07680.37;31520 B07680.71;31558 B07680.40;31903 B0\
    7680.61;31948 B07680.41;33526 B07680.72;33604 B07680.44;34035 B07680.63;34126 B07680.45;34400 \
    B07680.73;34438 B07680.48;34502 B07680.65;34574 B07680.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (64895) 8388608, degreeTerms% "06689 1;06692 \
    -1;18479 -1;18750 -1;19618 -1;19814 -1;22814 -1;23082 -1;23333 -1;23426 -1;26127 -1;26348 \
    -1;27075 -1;27212 -1;30636 -1;30676 -1;31156 -1;31204 -1;28667 -1;28799 -1;29362 -1;29518 \
    -1;31520 -1;31558 -1;31903 -1;31948 -1;33535 -1;33613 -1;34045 -1;34136 -1;34400 -1;34438 \
    -1;34502 -1;34574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06692 B07680.17;18479 B07680.74;18750 B07680.22;19618 B07680.52;19814 B07680.23;22814 B07680.6\
    7;23082 B07680.24;23333 B07680.53;23426 B07680.25;26127 B07680.75;26348 B07680.30;27075 B07680\
    .56;27212 B07680.31;30636 B07680.69;30676 B07680.32;31156 B07680.57;31204 B07680.33;28667 B076\
    80.76;28799 B07680.38;29362 B07680.60;29518 B07680.39;31520 B07680.71;31558 B07680.40;31903 B0\
    7680.61;31948 B07680.41;33535 B07680.77;33613 B07680.46;34045 B07680.64;34136 B07680.47;34400 \
    B07680.73;34438 B07680.48;34502 B07680.65;34574 B07680.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-5910105) 67108864, degreeTerms% "06689 1;06\
    691 -1;21940 -1;22372 -1;24338 -1;24418 -1;26114 -1;26325 -1;27059 -1;27204 -1;26127 -1;26\
    348 -1;27075 -1;27212 -1;30636 -1;30676 -1;31156 -1;31204 -1;32338 -1;32386 -1;32860 -1;32\
    918 -1;33526 -1;33604 -1;34035 -1;34126 -1;33535 -1;33613 -1;34045 -1;34136 -1;34400 -1;34\
    438 -1;34502 -1;34574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06691 B07680.17;21940 B07680.78;22372 B07680.26;24338 B07680.54;24418 B07680.27;26114 B07680.6\
    8;26325 B07680.28;27059 B07680.55;27204 B07680.29;26127 B07680.75;26348 B07680.30;27075 B07680\
    .56;27212 B07680.31;30636 B07680.69;30676 B07680.32;31156 B07680.57;31204 B07680.33;32338 B076\
    80.79;32386 B07680.42;32860 B07680.62;32918 B07680.43;33526 B07680.72;33604 B07680.44;34035 B0\
    7680.63;34126 B07680.45;33535 B07680.77;33613 B07680.46;34045 B07680.64;34136 B07680.47;34400 \
    B07680.73;34438 B07680.48;34502 B07680.65;34574 B07680.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1054735) 33554432, degreeTerms% "06689 1;06\
    690 -1;25066 -1;25250 -1;25434 -1;25495 -1;28659 -1;28791 -1;29353 -1;29509 -1;28667 -1;28\
    799 -1;29362 -1;29518 -1;31520 -1;31558 -1;31903 -1;31948 -1;32338 -1;32386 -1;32860 -1;32\
    918 -1;33526 -1;33604 -1;34035 -1;34126 -1;33535 -1;33613 -1;34045 -1;34136 -1;34400 -1;34\
    438 -1;34502 -1;34574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06690 B07680.17;25066 B07680.80;25250 B07680.34;25434 B07680.58;25495 B07680.35;28659 B07680.7\
    0;28791 B07680.36;29353 B07680.59;29509 B07680.37;28667 B07680.76;28799 B07680.38;29362 B07680\
    .60;29518 B07680.39;31520 B07680.71;31558 B07680.40;31903 B07680.61;31948 B07680.41;32338 B076\
    80.79;32386 B07680.42;32860 B07680.62;32918 B07680.43;33526 B07680.72;33604 B07680.44;34035 B0\
    7680.63;34126 B07680.45;33535 B07680.77;33613 B07680.46;34045 B07680.64;34136 B07680.47;34400 \
    B07680.73;34438 B07680.48;34502 B07680.65;34574 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03191 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1849247) 33554432, degreeTerms% "03191 1;03196 \
    -1;06702 -1;08100 -1;10473 -1;11517 -1;10529 -1;11562 -1;13873 -1;14360 -1;12900 -1;14515 -1;1\
    4712 -1;15168 -1;14843 -1;15218 -1;15484 -1;15668 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03196 B07680.0;06702 B07680.17;08100 B07680.81;10473 B07680.82;11517 B07680.83;10529 B076\
      80.84;11562 B07680.85;13873 B07680.86;14360 B07680.87;12900 B07680.2;14515 B07680.115;14\
      712 B07680.6;15168 B07680.8;14843 B07680.10;15218 B07680.110;15484 B07680.14;15668 B0768\
      0.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03191 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-709447) 33554432, degreeTerms% "03191 1;03195 \
    -1;06727 -1;08100 -1;10548 -1;11517 -1;10569 -1;11562 -1;13944 -1;14360 -1;12865 -1;14515 -1;1\
    4743 -1;15168 -1;14770 -1;15218 -1;15497 -1;15668 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03195 B07680.0;06727 B07680.91;08100 B07680.81;10548 B07680.92;11517 B07680.83;10569 B076\
      80.93;11562 B07680.85;13944 B07680.94;14360 B07680.87;12865 B07680.3;14515 B07680.115;14\
      743 B07680.7;15168 B07680.8;14770 B07680.11;15218 B07680.110;15497 B07680.15;15668 B0768\
      0.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03191 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-633345) 8388608, degreeTerms% "03191 1;03194 -\
    1;08390 -1;10473 -1;10548 -1;11517 -1;11043 -1;13873 -1;13944 -1;14360 -1;11145 -1;14712 -1;14\
    743 -1;15168 -1;11818 -1;15484 -1;15497 -1;15668 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03194 B07680.0;08390 B07680.97;10473 B07680.82;10548 B07680.92;11517 B07680.83;11043 B076\
      80.98;13873 B07680.86;13944 B07680.94;14360 B07680.87;11145 B07680.5;14712 B07680.6;1474\
      3 B07680.7;15168 B07680.8;11818 B07680.13;15484 B07680.14;15497 B07680.15;15668 B07680.1\
      6"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03191 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1592919) 67108864, degreeTerms% "03191 1;0\
    3193 -1;08463 -1;10529 -1;10569 -1;11562 -1;11043 -1;13873 -1;13944 -1;14360 -1;11225 -1;1\
    4843 -1;14770 -1;15218 -1;11818 -1;15484 -1;15497 -1;15668 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03193 B07680.0;08463 B07680.102;10529 B07680.84;10569 B07680.93;11562 B07680.85;11043 B07680.9\
    8;13873 B07680.86;13944 B07680.94;14360 B07680.87;11225 B07680.114;14843 B07680.10;14770 B0768\
    0.11;15218 B07680.110;11818 B07680.13;15484 B07680.14;15497 B07680.15;15668 B07680.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03191 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-171627) 4194304, degreeTerms% "03191 1;03192 -\
    1;09120 -1;12900 -1;12865 -1;14515 -1;11145 -1;14712 -1;14743 -1;15168 -1;11225 -1;14843 -1;14\
    770 -1;15218 -1;11818 -1;15484 -1;15497 -1;15668 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03192 B07680.0;09120 B07680.116;12900 B07680.2;12865 B07680.3;14515 B07680.115;11145 B07680.5;\
    14712 B07680.6;14743 B07680.7;15168 B07680.8;11225 B07680.114;14843 B07680.10;14770 B07680.11;\
    15218 B07680.110;11818 B07680.13;15484 B07680.14;15497 B07680.15;15668 B07680.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-6037) 1048576, degreeTerms% "06696 1;0670\
    2 -1;16622 -1;17397 -1;18745 -1;19808 -1;18754 -1;19817 -1;23083 -1;23427 -1;22369 -1;2441\
    7 -1;26324 -1;27203 -1;26351 -1;27214 -1;30677 -1;31205 -1;25251 -1;25496 -1;28792 -1;2951\
    0 -1;28801 -1;29520 -1;31559 -1;31949 -1;32387 -1;32919 -1;33605 -1;34127 -1;33615 -1;3413\
    8 -1;34439 -1;34575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06702 B07680.17;16622 B07680.18;17397 B07680.19;18745 B07680.20;19808 B07680.21;18754 B07680.2\
    2;19817 B07680.23;23083 B07680.24;23427 B07680.25;22369 B07680.26;24417 B07680.27;26324 B07680\
    .28;27203 B07680.29;26351 B07680.30;27214 B07680.31;30677 B07680.32;31205 B07680.33;25251 B076\
    80.34;25496 B07680.35;28792 B07680.36;29510 B07680.37;28801 B07680.38;29520 B07680.39;31559 B0\
    7680.40;31949 B07680.41;32387 B07680.42;32919 B07680.43;33605 B07680.44;34127 B07680.45;33615 \
    B07680.46;34138 B07680.47;34439 B07680.48;34575 B07680.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2364013) 33554432, degreeTerms% "06696 1;0\
    6701 -1;17242 -1;17397 -1;19612 -1;19808 -1;19621 -1;19817 -1;23335 -1;23427 -1;24336 -1;2\
    4417 -1;27058 -1;27203 -1;27077 -1;27214 -1;31157 -1;31205 -1;25435 -1;25496 -1;29354 -1;2\
    9510 -1;29364 -1;29520 -1;31904 -1;31949 -1;32861 -1;32919 -1;34036 -1;34127 -1;34047 -1;3\
    4138 -1;34503 -1;34575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06701 B07680.17;17242 B07680.50;17397 B07680.19;19612 B07680.51;19808 B07680.21;19621 B07680.5\
    2;19817 B07680.23;23335 B07680.53;23427 B07680.25;24336 B07680.54;24417 B07680.27;27058 B07680\
    .55;27203 B07680.29;27077 B07680.56;27214 B07680.31;31157 B07680.57;31205 B07680.33;25435 B076\
    80.58;25496 B07680.35;29354 B07680.59;29510 B07680.37;29364 B07680.60;29520 B07680.39;31904 B0\
    7680.61;31949 B07680.41;32861 B07680.62;32919 B07680.43;34036 B07680.63;34127 B07680.45;34047 \
    B07680.64;34138 B07680.47;34503 B07680.65;34575 B07680.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07728
end
end

/- ENReplay.Batches.Degree.B0121 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07744


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-178409) 16777216, degreeTerms% "06696 1;06700 -\
    1;18475 -1;18745 -1;19612 -1;19808 -1;22815 -1;23083 -1;23335 -1;23427 -1;26113 -1;26324 -1;27\
    058 -1;27203 -1;30637 -1;30677 -1;31157 -1;31205 -1;28660 -1;28792 -1;29354 -1;29510 -1;31521 \
    -1;31559 -1;31904 -1;31949 -1;33527 -1;33605 -1;34036 -1;34127 -1;34401 -1;34439 -1;34503 -1;3\
    4575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06700 B07680.17;18475 B07680.66;18745 B07680.20;19612 B07680.51;19808 B07680.21;22815 B07680.6\
    7;23083 B07680.24;23335 B07680.53;23427 B07680.25;26113 B07680.68;26324 B07680.28;27058 B07680\
    .55;27203 B07680.29;30637 B07680.69;30677 B07680.32;31157 B07680.57;31205 B07680.33;28660 B076\
    80.70;28792 B07680.36;29354 B07680.59;29510 B07680.37;31521 B07680.71;31559 B07680.40;31904 B0\
    7680.61;31949 B07680.41;33527 B07680.72;33605 B07680.44;34036 B07680.63;34127 B07680.45;34401 \
    B07680.73;34439 B07680.48;34503 B07680.65;34575 B07680.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-789031) 67108864, degreeTerms% "06696 1;06699 -\
    1;18483 -1;18754 -1;19621 -1;19817 -1;22815 -1;23083 -1;23335 -1;23427 -1;26130 -1;26351 -1;27\
    077 -1;27214 -1;30637 -1;30677 -1;31157 -1;31205 -1;28669 -1;28801 -1;29364 -1;29520 -1;31521 \
    -1;31559 -1;31904 -1;31949 -1;33537 -1;33615 -1;34047 -1;34138 -1;34401 -1;34439 -1;34503 -1;3\
    4575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06699 B07680.17;18483 B07680.74;18754 B07680.22;19621 B07680.52;19817 B07680.23;22815 B07680.6\
    7;23083 B07680.24;23335 B07680.53;23427 B07680.25;26130 B07680.75;26351 B07680.30;27077 B07680\
    .56;27214 B07680.31;30637 B07680.69;30677 B07680.32;31157 B07680.57;31205 B07680.33;28669 B076\
    80.76;28801 B07680.38;29364 B07680.60;29520 B07680.39;31521 B07680.71;31559 B07680.40;31904 B0\
    7680.61;31949 B07680.41;33537 B07680.77;33615 B07680.46;34047 B07680.64;34138 B07680.47;34401 \
    B07680.73;34439 B07680.48;34503 B07680.65;34575 B07680.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1906287) 67108864, degreeTerms% "06696 1;06\
    698 -1;21937 -1;22369 -1;24336 -1;24417 -1;26113 -1;26324 -1;27058 -1;27203 -1;26130 -1;26\
    351 -1;27077 -1;27214 -1;30637 -1;30677 -1;31157 -1;31205 -1;32339 -1;32387 -1;32861 -1;32\
    919 -1;33527 -1;33605 -1;34036 -1;34127 -1;33537 -1;33615 -1;34047 -1;34138 -1;34401 -1;34\
    439 -1;34503 -1;34575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06698 B07680.17;21937 B07680.78;22369 B07680.26;24336 B07680.54;24417 B07680.27;26113 B07680.6\
    8;26324 B07680.28;27058 B07680.55;27203 B07680.29;26130 B07680.75;26351 B07680.30;27077 B07680\
    .56;27214 B07680.31;30637 B07680.69;30677 B07680.32;31157 B07680.57;31205 B07680.33;32339 B076\
    80.79;32387 B07680.42;32861 B07680.62;32919 B07680.43;33527 B07680.72;33605 B07680.44;34036 B0\
    7680.63;34127 B07680.45;33537 B07680.77;33615 B07680.46;34047 B07680.64;34138 B07680.47;34401 \
    B07680.73;34439 B07680.48;34503 B07680.65;34575 B07680.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2173259) 67108864, degreeTerms% "06696 1;06\
    697 -1;25067 -1;25251 -1;25435 -1;25496 -1;28660 -1;28792 -1;29354 -1;29510 -1;28669 -1;28\
    801 -1;29364 -1;29520 -1;31521 -1;31559 -1;31904 -1;31949 -1;32339 -1;32387 -1;32861 -1;32\
    919 -1;33527 -1;33605 -1;34036 -1;34127 -1;33537 -1;33615 -1;34047 -1;34138 -1;34401 -1;34\
    439 -1;34503 -1;34575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06697 B07680.17;25067 B07680.80;25251 B07680.34;25435 B07680.58;25496 B07680.35;28660 B07680.7\
    0;28792 B07680.36;29354 B07680.59;29510 B07680.37;28669 B07680.76;28801 B07680.38;29364 B07680\
    .60;29520 B07680.39;31521 B07680.71;31559 B07680.40;31904 B07680.61;31949 B07680.41;32339 B076\
    80.79;32387 B07680.42;32861 B07680.62;32919 B07680.43;33527 B07680.72;33605 B07680.44;34036 B0\
    7680.63;34127 B07680.45;33537 B07680.77;33615 B07680.46;34047 B07680.64;34138 B07680.47;34401 \
    B07680.73;34439 B07680.48;34503 B07680.65;34575 B07680.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03212 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-89141) 33554432, degreeTerms% "03212 1;0321\
    7 -1;06709 -1;08106 -1;10452 -1;11524 -1;10508 -1;11569 -1;13880 -1;14367 -1;12928 -1;1452\
    5 -1;14700 -1;15189 -1;14799 -1;15239 -1;15430 -1;15675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03217 B07680.0;06709 B07680.17;08106 B07680.81;10452 B07680.82;11524 B07680.83;10508 B076\
      80.84;11569 B07680.85;13880 B07680.86;14367 B07680.87;12928 B07680.2;14525 B07680.4;1470\
      0 B07680.6;15189 B07680.8;14799 B07680.112;15239 B07680.12;15430 B07680.14;15675 B07680.\
      16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03212 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-27981) 33554432, degreeTerms% "03212 1;0321\
    6 -1;06791 -1;08106 -1;10632 -1;11524 -1;10674 -1;11569 -1;13990 -1;14367 -1;13021 -1;1452\
    5 -1;14730 -1;15189 -1;14822 -1;15239 -1;15435 -1;15675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03216 B07680.0;06791 B07680.91;08106 B07680.81;10632 B07680.92;11524 B07680.83;10674 B076\
      80.93;11569 B07680.85;13990 B07680.94;14367 B07680.87;13021 B07680.3;14525 B07680.4;1473\
      0 B07680.7;15189 B07680.8;14822 B07680.95;15239 B07680.12;15435 B07680.15;15675 B07680.1\
      6"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03212 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (44779) 33554432, degreeTerms% "03212 1;03215 -1;\
    08355 -1;10452 -1;10632 -1;11524 -1;10979 -1;13880 -1;13990 -1;14367 -1;11085 -1;14700 -1;1473\
    0 -1;15189 -1;11778 -1;15430 -1;15435 -1;15675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03215 B07680.0;08355 B07680.97;10452 B07680.82;10632 B07680.92;11524 B07680.83;10979 B076\
      80.98;13880 B07680.86;13990 B07680.94;14367 B07680.87;11085 B07680.5;14700 B07680.6;1473\
      0 B07680.7;15189 B07680.8;11778 B07680.13;15430 B07680.14;15435 B07680.15;15675 B07680.1\
      6"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03212 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (10707) 16777216, degreeTerms% "03212 1;03214 -1;\
    08409 -1;10508 -1;10674 -1;11569 -1;10979 -1;13880 -1;13990 -1;14367 -1;11111 -1;14799 -1;1482\
    2 -1;15239 -1;11778 -1;15430 -1;15435 -1;15675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03214 B07680.0;08409 B07680.102;10508 B07680.84;10674 B07680.93;11569 B07680.85;10979 B07680.9\
    8;13880 B07680.86;13990 B07680.94;14367 B07680.87;11111 B07680.9;14799 B07680.112;14822 B07680\
    .95;15239 B07680.12;11778 B07680.13;15430 B07680.14;15435 B07680.15;15675 B07680.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03212 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-705867) 33554432, degreeTerms% "03212 1;03213 -\
    1;09150 -1;12928 -1;13021 -1;14525 -1;11085 -1;14700 -1;14730 -1;15189 -1;11111 -1;14799 -1;14\
    822 -1;15239 -1;11778 -1;15430 -1;15435 -1;15675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03213 B07680.0;09150 B07680.1;12928 B07680.2;13021 B07680.3;14525 B07680.4;11085 B07680.5;1470\
    0 B07680.6;14730 B07680.7;15189 B07680.8;11111 B07680.9;14799 B07680.112;14822 B07680.95;1523\
    9 B07680.12;11778 B07680.13;15430 B07680.14;15435 B07680.15;15675 B07680.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1345817) 67108864, degreeTerms% "06703 1;06\
    709 -1;16623 -1;17398 -1;18742 -1;19809 -1;18751 -1;19818 -1;23084 -1;23428 -1;22373 -1;24\
    419 -1;26323 -1;27206 -1;26350 -1;27217 -1;30678 -1;31206 -1;25253 -1;25498 -1;28795 -1;29\
    513 -1;28804 -1;29523 -1;31560 -1;31950 -1;32388 -1;32920 -1;33606 -1;34128 -1;33616 -1;34\
    139 -1;34440 -1;34576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06709 B07680.17;16623 B07680.18;17398 B07680.19;18742 B07680.20;19809 B07680.21;18751 B07680.2\
    2;19818 B07680.23;23084 B07680.24;23428 B07680.25;22373 B07680.26;24419 B07680.27;26323 B07680\
    .28;27206 B07680.29;26350 B07680.30;27217 B07680.31;30678 B07680.32;31206 B07680.33;25253 B076\
    80.34;25498 B07680.35;28795 B07680.36;29513 B07680.37;28804 B07680.38;29523 B07680.39;31560 B0\
    7680.40;31950 B07680.41;32388 B07680.42;32920 B07680.43;33606 B07680.44;34128 B07680.45;33616 \
    B07680.46;34139 B07680.47;34440 B07680.48;34576 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-263457) 67108864, degreeTerms% "06703 1;06\
    708 -1;17244 -1;17398 -1;19613 -1;19809 -1;19622 -1;19818 -1;23336 -1;23428 -1;24341 -1;24\
    419 -1;27061 -1;27206 -1;27080 -1;27217 -1;31158 -1;31206 -1;25437 -1;25498 -1;29357 -1;29\
    513 -1;29367 -1;29523 -1;31905 -1;31950 -1;32862 -1;32920 -1;34037 -1;34128 -1;34048 -1;34\
    139 -1;34504 -1;34576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06708 B07680.17;17244 B07680.50;17398 B07680.19;19613 B07680.51;19809 B07680.21;19622 B07680.5\
    2;19818 B07680.23;23336 B07680.53;23428 B07680.25;24341 B07680.54;24419 B07680.27;27061 B07680\
    .55;27206 B07680.29;27080 B07680.56;27217 B07680.31;31158 B07680.57;31206 B07680.33;25437 B076\
    80.58;25498 B07680.35;29357 B07680.59;29513 B07680.37;29367 B07680.60;29523 B07680.39;31905 B0\
    7680.61;31950 B07680.41;32862 B07680.62;32920 B07680.43;34037 B07680.63;34128 B07680.45;34048 \
    B07680.64;34139 B07680.47;34504 B07680.65;34576 B07680.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-11487) 33554432, degreeTerms% "06703 1;06707 -\
    1;18472 -1;18742 -1;19613 -1;19809 -1;22816 -1;23084 -1;23336 -1;23428 -1;26112 -1;26323 -1;27\
    061 -1;27206 -1;30638 -1;30678 -1;31158 -1;31206 -1;28663 -1;28795 -1;29357 -1;29513 -1;31522 \
    -1;31560 -1;31905 -1;31950 -1;33528 -1;33606 -1;34037 -1;34128 -1;34402 -1;34440 -1;34504 -1;3\
    4576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06707 B07680.17;18472 B07680.66;18742 B07680.20;19613 B07680.51;19809 B07680.21;22816 B07680.6\
    7;23084 B07680.24;23336 B07680.53;23428 B07680.25;26112 B07680.68;26323 B07680.28;27061 B07680\
    .55;27206 B07680.29;30638 B07680.69;30678 B07680.32;31158 B07680.57;31206 B07680.33;28663 B076\
    80.70;28795 B07680.36;29357 B07680.59;29513 B07680.37;31522 B07680.71;31560 B07680.40;31905 B0\
    7680.61;31950 B07680.41;33528 B07680.72;33606 B07680.44;34037 B07680.63;34128 B07680.45;34402 \
    B07680.73;34440 B07680.48;34504 B07680.65;34576 B07680.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1083677) 67108864, degreeTerms% "06703 1;0\
    6706 -1;18480 -1;18751 -1;19622 -1;19818 -1;22816 -1;23084 -1;23336 -1;23428 -1;26129 -1;2\
    6350 -1;27080 -1;27217 -1;30638 -1;30678 -1;31158 -1;31206 -1;28672 -1;28804 -1;29367 -1;2\
    9523 -1;31522 -1;31560 -1;31905 -1;31950 -1;33538 -1;33616 -1;34048 -1;34139 -1;34402 -1;3\
    4440 -1;34504 -1;34576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06706 B07680.17;18480 B07680.74;18751 B07680.22;19622 B07680.52;19818 B07680.23;22816 B07680.6\
    7;23084 B07680.24;23336 B07680.53;23428 B07680.25;26129 B07680.75;26350 B07680.30;27080 B07680\
    .56;27217 B07680.31;30638 B07680.69;30678 B07680.32;31158 B07680.57;31206 B07680.33;28672 B076\
    80.76;28804 B07680.38;29367 B07680.60;29523 B07680.39;31522 B07680.71;31560 B07680.40;31905 B0\
    7680.61;31950 B07680.41;33538 B07680.77;33616 B07680.46;34048 B07680.64;34139 B07680.47;34402 \
    B07680.73;34440 B07680.48;34504 B07680.65;34576 B07680.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-232583) 33554432, degreeTerms% "06703 1;06\
    705 -1;21941 -1;22373 -1;24341 -1;24419 -1;26112 -1;26323 -1;27061 -1;27206 -1;26129 -1;26\
    350 -1;27080 -1;27217 -1;30638 -1;30678 -1;31158 -1;31206 -1;32340 -1;32388 -1;32862 -1;32\
    920 -1;33528 -1;33606 -1;34037 -1;34128 -1;33538 -1;33616 -1;34048 -1;34139 -1;34402 -1;34\
    440 -1;34504 -1;34576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06705 B07680.17;21941 B07680.78;22373 B07680.26;24341 B07680.54;24419 B07680.27;26112 B07680.6\
    8;26323 B07680.28;27061 B07680.55;27206 B07680.29;26129 B07680.75;26350 B07680.30;27080 B07680\
    .56;27217 B07680.31;30638 B07680.69;30678 B07680.32;31158 B07680.57;31206 B07680.33;32340 B076\
    80.79;32388 B07680.42;32862 B07680.62;32920 B07680.43;33528 B07680.72;33606 B07680.44;34037 B0\
    7680.63;34128 B07680.45;33538 B07680.77;33616 B07680.46;34048 B07680.64;34139 B07680.47;34402 \
    B07680.73;34440 B07680.48;34504 B07680.65;34576 B07680.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1150529) 67108864, degreeTerms% "06703 1;0\
    6704 -1;25069 -1;25253 -1;25437 -1;25498 -1;28663 -1;28795 -1;29357 -1;29513 -1;28672 -1;2\
    8804 -1;29367 -1;29523 -1;31522 -1;31560 -1;31905 -1;31950 -1;32340 -1;32388 -1;32862 -1;3\
    2920 -1;33528 -1;33606 -1;34037 -1;34128 -1;33538 -1;33616 -1;34048 -1;34139 -1;34402 -1;3\
    4440 -1;34504 -1;34576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06704 B07680.17;25069 B07680.80;25253 B07680.34;25437 B07680.58;25498 B07680.35;28663 B07680.7\
    0;28795 B07680.36;29357 B07680.59;29513 B07680.37;28672 B07680.76;28804 B07680.38;29367 B07680\
    .60;29523 B07680.39;31522 B07680.71;31560 B07680.40;31905 B07680.61;31950 B07680.41;32340 B076\
    80.79;32388 B07680.42;32862 B07680.62;32920 B07680.43;33528 B07680.72;33606 B07680.44;34037 B0\
    7680.63;34128 B07680.45;33538 B07680.77;33616 B07680.46;34048 B07680.64;34139 B07680.47;34402 \
    B07680.73;34440 B07680.48;34504 B07680.65;34576 B07680.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03229 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-139797) 16777216, degreeTerms% "03229 1;03233 \
    -1;06715 -1;08112 -1;10536 -2;11582 -2;13938 -1;14378 -1;12835 -1;14496 -1;14726 -2;15203 -2;1\
    5490 -1;15681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03233 B07680.0;06715 B07680.17;08112 B07680.81;10536 B07680.82;11582 B07680.83;10536 B076\
      80.84;11582 B07680.85;13938 B07680.86;14378 B07680.87;12835 B07680.2;14496 B07680.101;14\
      726 B07680.88;15203 B07680.8;14726 B07680.10;15203 B07680.89;15490 B07680.90;15681 B0768\
      0.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07760


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03229 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-326325) 8388608, degreeTerms% "03229 1;0323\
    2 -1;06797 -1;08112 -1;10723 -2;11582 -2;14010 -1;14378 -1;12963 -1;14496 -1;14860 -2;1520\
    3 -2;15507 -1;15681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03232 B07680.0;06797 B07680.91;08112 B07680.81;10723 B07680.92;11582 B07680.83;10723 B076\
      80.93;11582 B07680.85;14010 B07680.94;14378 B07680.87;12963 B07680.3;14496 B07680.101;14\
      860 B07680.7;15203 B07680.8;14860 B07680.95;15203 B07680.89;15507 B07680.15;15681 B07680\
      .16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03229 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-955575) 67108864, degreeTerms% "03229 1;03231 -\
    1;08470 -1;10536 -1;10723 -1;11582 -1;11068 -1;13938 -1;14010 -1;14378 -1;11199 -1;14726 -1;14\
    860 -1;15203 -1;11824 -1;15490 -1;15507 -1;15681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03231 B07680.96;08470 B07680.97;10536 B07680.82;10723 B07680.92;11582 B07680.83;11068 B07680.9\
    8;13938 B07680.86;14010 B07680.94;14378 B07680.87;11199 B07680.5;14726 B07680.88;14860 B07680.\
    7;15203 B07680.8;11824 B07680.13;15490 B07680.90;15507 B07680.15;15681 B07680.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-955575) 67108864, degreeTerms% "03229 1;03231 -\
    1;08470 -1;10536 -1;10723 -1;11582 -1;11068 -1;13938 -1;14010 -1;14378 -1;11199 -1;14726 -1;14\
    860 -1;15203 -1;11824 -1;15490 -1;15507 -1;15681 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03229 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4066955) 67108864, degreeTerms% "03229 1;03230 \
    -1;09091 -1;12835 -1;12963 -1;14496 -1;11199 -2;14726 -2;14860 -2;15203 -2;11824 -1;15490 -1;1\
    5507 -1;15681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03230 B07680.0;09091 B07680.1;12835 B07680.2;12963 B07680.3;14496 B07680.101;11199 B07680.5;14\
    726 B07680.88;14860 B07680.7;15203 B07680.8;11199 B07680.9;14726 B07680.10;14860 B07680.95;152\
    03 B07680.89;11824 B07680.13;15490 B07680.90;15507 B07680.15;15681 B07680.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06710 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-635651) 33554432, degreeTerms% "06710 1;06715 -\
    1;16624 -1;17399 -1;18755 -2;19820 -2;23094 -1;23430 -1;22357 -1;24412 -1;26327 -2;27208 -2;30\
    679 -1;31207 -1;25254 -1;25506 -1;28813 -2;29533 -2;31561 -1;31951 -1;32389 -1;32921 -1;33617 \
    -2;34140 -2;34441 -1;34577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06715 B07680.17;16624 B07680.18;17399 B07680.19;18755 B07680.20;19820 B07680.21;18755 B07680.2\
    2;19820 B07680.23;23094 B07680.24;23430 B07680.25;22357 B07680.26;24412 B07680.103;26327 B0768\
    0.28;27208 B07680.29;26327 B07680.30;27208 B07680.99;30679 B07680.32;31207 B07680.33;25254 B07\
    680.34;25506 B07680.35;28813 B07680.36;29533 B07680.37;28813 B07680.38;29533 B07680.39;31561 B\
    07680.40;31951 B07680.41;32389 B07680.42;32921 B07680.43;33617 B07680.44;34140 B07680.45;3361\
    7 B07680.46;34140 B07680.47;34441 B07680.48;34577 B07680.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06710 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-4390051) 67108864, degreeTerms% "06710 1;06714 \
    -1;17245 -1;17399 -1;19624 -2;19820 -2;23339 -1;23430 -1;24325 -1;24412 -1;27063 -2;27208 -2;3\
    1159 -1;31207 -1;25444 -1;25506 -1;29377 -2;29533 -2;31906 -1;31951 -1;32863 -1;32921 -1;3404\
    9 -2;34140 -2;34505 -1;34577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06714 B07680.17;17245 B07680.50;17399 B07680.19;19624 B07680.51;19820 B07680.21;19624 B07680.5\
    2;19820 B07680.23;23339 B07680.53;23430 B07680.25;24325 B07680.54;24412 B07680.103;27063 B0768\
    0.55;27208 B07680.29;27063 B07680.56;27208 B07680.99;31159 B07680.57;31207 B07680.33;25444 B07\
    680.58;25506 B07680.35;29377 B07680.59;29533 B07680.37;29377 B07680.60;29533 B07680.39;31906 B\
    07680.104;31951 B07680.41;32863 B07680.62;32921 B07680.43;34049 B07680.63;34140 B07680.45;3404\
    9 B07680.64;34140 B07680.47;34505 B07680.65;34577 B07680.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06710 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-312657) 8388608, degreeTerms% "06710 1;0671\
    3 -1;18484 -1;18755 -1;19624 -1;19820 -1;22819 -1;23094 -1;23339 -1;23430 -1;26116 -1;2632\
    7 -1;27063 -1;27208 -1;30639 -1;30679 -1;31159 -1;31207 -1;28681 -1;28813 -1;29377 -1;2953\
    3 -1;31523 -1;31561 -1;31906 -1;31951 -1;33539 -1;33617 -1;34049 -1;34140 -1;34403 -1;3444\
    1 -1;34505 -1;34577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06713 B07680.100;18484 B07680.66;18755 B07680.20;19624 B07680.51;19820 B07680.21;22819 B07680.\
    67;23094 B07680.24;23339 B07680.53;23430 B07680.25;26116 B07680.68;26327 B07680.28;27063 B0768\
    0.55;27208 B07680.29;30639 B07680.69;30679 B07680.32;31159 B07680.57;31207 B07680.33;28681 B07\
    680.70;28813 B07680.36;29377 B07680.59;29533 B07680.37;31523 B07680.105;31561 B07680.40;31906 \
    B07680.104;31951 B07680.41;33539 B07680.72;33617 B07680.44;34049 B07680.63;34140 B07680.45;344\
    03 B07680.73;34441 B07680.48;34505 B07680.65;34577 B07680.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-312657) 8388608, degreeTerms% "06710 1;0671\
    3 -1;18484 -1;18755 -1;19624 -1;19820 -1;22819 -1;23094 -1;23339 -1;23430 -1;26116 -1;2632\
    7 -1;27063 -1;27208 -1;30639 -1;30679 -1;31159 -1;31207 -1;28681 -1;28813 -1;29377 -1;2953\
    3 -1;31523 -1;31561 -1;31906 -1;31951 -1;33539 -1;33617 -1;34049 -1;34140 -1;34403 -1;3444\
    1 -1;34505 -1;34577 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06710 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3205309) 67108864, degreeTerms% "06710 1;06712 \
    -1;21927 -1;22357 -1;24325 -1;24412 -1;26116 -2;26327 -2;27063 -2;27208 -2;30639 -1;30679 -1;3\
    1159 -1;31207 -1;32341 -1;32389 -1;32863 -1;32921 -1;33539 -2;33617 -2;34049 -2;34140 -2;3440\
    3 -1;34441 -1;34505 -1;34577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06712 B07680.17;21927 B07680.78;22357 B07680.26;24325 B07680.54;24412 B07680.103;26116 B07680.\
    68;26327 B07680.28;27063 B07680.55;27208 B07680.29;26116 B07680.75;26327 B07680.30;27063 B0768\
    0.56;27208 B07680.99;30639 B07680.69;30679 B07680.32;31159 B07680.57;31207 B07680.33;32341 B07\
    680.79;32389 B07680.42;32863 B07680.62;32921 B07680.43;33539 B07680.72;33617 B07680.44;34049 B\
    07680.63;34140 B07680.45;33539 B07680.77;33617 B07680.46;34049 B07680.64;34140 B07680.47;3440\
    3 B07680.73;34441 B07680.48;34505 B07680.65;34577 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06710 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2833413) 67108864, degreeTerms% "06710 1;06711 \
    -1;25070 -1;25254 -1;25444 -1;25506 -1;28681 -2;28813 -2;29377 -2;29533 -2;31523 -1;31561 -1;3\
    1906 -1;31951 -1;32341 -1;32389 -1;32863 -1;32921 -1;33539 -2;33617 -2;34049 -2;34140 -2;3440\
    3 -1;34441 -1;34505 -1;34577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06711 B07680.17;25070 B07680.80;25254 B07680.34;25444 B07680.58;25506 B07680.35;28681 B07680.7\
    0;28813 B07680.36;29377 B07680.59;29533 B07680.37;28681 B07680.76;28813 B07680.38;29377 B07680\
    .60;29533 B07680.39;31523 B07680.105;31561 B07680.40;31906 B07680.104;31951 B07680.41;32341 B0\
    7680.79;32389 B07680.42;32863 B07680.62;32921 B07680.43;33539 B07680.72;33617 B07680.44;34049 \
    B07680.63;34140 B07680.45;33539 B07680.77;33617 B07680.46;34049 B07680.64;34140 B07680.47;3440\
    3 B07680.73;34441 B07680.48;34505 B07680.65;34577 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06716 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-516045) 67108864, degreeTerms% "06716 1;06721 \
    -1;16625 -1;17401 -1;18757 -2;19821 -2;23095 -1;23431 -1;22360 -1;24415 -1;26330 -2;27210 -2;3\
    0680 -1;31208 -1;25241 -1;25500 -1;28806 -2;29525 -2;31562 -1;31952 -1;32390 -1;32922 -1;3361\
    8 -2;34141 -2;34442 -1;34578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06721 B07680.17;16625 B07680.18;17401 B07680.19;18757 B07680.20;19821 B07680.21;18757 B07680.2\
    2;19821 B07680.23;23095 B07680.24;23431 B07680.25;22360 B07680.26;24415 B07680.103;26330 B0768\
    0.28;27210 B07680.29;26330 B07680.30;27210 B07680.99;30680 B07680.32;31208 B07680.33;25241 B07\
    680.34;25500 B07680.35;28806 B07680.36;29525 B07680.37;28806 B07680.38;29525 B07680.39;31562 B\
    07680.40;31952 B07680.41;32390 B07680.42;32922 B07680.43;33618 B07680.44;34141 B07680.45;3361\
    8 B07680.46;34141 B07680.47;34442 B07680.48;34578 B07680.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06716 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (164999) 67108864, degreeTerms% "06716 1;06720 -\
    1;17246 -1;17401 -1;19625 -2;19821 -2;23340 -1;23431 -1;24327 -1;24415 -1;27065 -2;27210 -2;31\
    160 -1;31208 -1;25439 -1;25500 -1;29369 -2;29525 -2;31907 -1;31952 -1;32864 -1;32922 -1;34050 \
    -2;34141 -2;34506 -1;34578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06720 B07680.17;17246 B07680.50;17401 B07680.19;19625 B07680.51;19821 B07680.21;19625 B07680.5\
    2;19821 B07680.23;23340 B07680.53;23431 B07680.25;24327 B07680.54;24415 B07680.103;27065 B0768\
    0.55;27210 B07680.29;27065 B07680.56;27210 B07680.99;31160 B07680.57;31208 B07680.33;25439 B07\
    680.58;25500 B07680.35;29369 B07680.59;29525 B07680.37;29369 B07680.60;29525 B07680.39;31907 B\
    07680.61;31952 B07680.41;32864 B07680.62;32922 B07680.43;34050 B07680.63;34141 B07680.45;3405\
    0 B07680.64;34141 B07680.47;34506 B07680.65;34578 B07680.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06716 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1131313) 67108864, degreeTerms% "06716 1;06\
    719 -1;18485 -1;18757 -1;19625 -1;19821 -1;22820 -1;23095 -1;23340 -1;23431 -1;26118 -1;26\
    330 -1;27065 -1;27210 -1;30640 -1;30680 -1;31160 -1;31208 -1;28674 -1;28806 -1;29369 -1;29\
    525 -1;31524 -1;31562 -1;31907 -1;31952 -1;33540 -1;33618 -1;34050 -1;34141 -1;34404 -1;34\
    442 -1;34506 -1;34578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06719 B07680.100;18485 B07680.66;18757 B07680.20;19625 B07680.51;19821 B07680.21;22820 B07680.\
    67;23095 B07680.24;23340 B07680.53;23431 B07680.25;26118 B07680.68;26330 B07680.28;27065 B0768\
    0.55;27210 B07680.29;30640 B07680.69;30680 B07680.32;31160 B07680.57;31208 B07680.33;28674 B07\
    680.70;28806 B07680.36;29369 B07680.59;29525 B07680.37;31524 B07680.71;31562 B07680.40;31907 B\
    07680.61;31952 B07680.41;33540 B07680.72;33618 B07680.44;34050 B07680.63;34141 B07680.45;3440\
    4 B07680.73;34442 B07680.48;34506 B07680.65;34578 B07680.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1131313) 67108864, degreeTerms% "06716 1;06\
    719 -1;18485 -1;18757 -1;19625 -1;19821 -1;22820 -1;23095 -1;23340 -1;23431 -1;26118 -1;26\
    330 -1;27065 -1;27210 -1;30640 -1;30680 -1;31160 -1;31208 -1;28674 -1;28806 -1;29369 -1;29\
    525 -1;31524 -1;31562 -1;31907 -1;31952 -1;33540 -1;33618 -1;34050 -1;34141 -1;34404 -1;34\
    442 -1;34506 -1;34578 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06716 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-27771) 16777216, degreeTerms% "06716 1;06718 -\
    1;21929 -1;22360 -1;24327 -1;24415 -1;26118 -2;26330 -2;27065 -2;27210 -2;30640 -1;30680 -1;31\
    160 -1;31208 -1;32342 -1;32390 -1;32864 -1;32922 -1;33540 -2;33618 -2;34050 -2;34141 -2;34404 \
    -1;34442 -1;34506 -1;34578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06718 B07680.17;21929 B07680.78;22360 B07680.26;24327 B07680.54;24415 B07680.103;26118 B07680.\
    68;26330 B07680.28;27065 B07680.55;27210 B07680.29;26118 B07680.75;26330 B07680.30;27065 B0768\
    0.56;27210 B07680.99;30640 B07680.69;30680 B07680.32;31160 B07680.57;31208 B07680.33;32342 B07\
    680.79;32390 B07680.42;32864 B07680.62;32922 B07680.43;33540 B07680.72;33618 B07680.44;34050 B\
    07680.63;34141 B07680.45;33540 B07680.77;33618 B07680.46;34050 B07680.64;34141 B07680.47;3440\
    4 B07680.73;34442 B07680.48;34506 B07680.65;34578 B07680.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06716 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-588651) 33554432, degreeTerms% "06716 1;06717 \
    -1;25057 -1;25241 -1;25439 -1;25500 -1;28674 -2;28806 -2;29369 -2;29525 -2;31524 -1;31562 -1;3\
    1907 -1;31952 -1;32342 -1;32390 -1;32864 -1;32922 -1;33540 -2;33618 -2;34050 -2;34141 -2;3440\
    4 -1;34442 -1;34506 -1;34578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06717 B07680.17;25057 B07680.80;25241 B07680.34;25439 B07680.58;25500 B07680.35;28674 B07680.7\
    0;28806 B07680.36;29369 B07680.59;29525 B07680.37;28674 B07680.76;28806 B07680.38;29369 B07680\
    .60;29525 B07680.39;31524 B07680.71;31562 B07680.40;31907 B07680.61;31952 B07680.41;32342 B076\
    80.79;32390 B07680.42;32864 B07680.62;32922 B07680.43;33540 B07680.72;33618 B07680.44;34050 B0\
    7680.63;34141 B07680.45;33540 B07680.77;33618 B07680.46;34050 B07680.64;34141 B07680.47;34404 \
    B07680.73;34442 B07680.48;34506 B07680.65;34578 B07680.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07776


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03186 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2509307) 67108864, degreeTerms% "03186 1;03190 \
    -1;06728 -1;08099 -1;10550 -1;11516 -1;10571 -1;11561 -1;13945 -1;14359 -1;12867 -1;14515 -1;1\
    4744 -1;15167 -1;14772 -1;15218 -1;15499 -1;15667 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03190 B07680.0;06728 B07680.91;08099 B07680.81;10550 B07680.92;11516 B07680.83;10571 B076\
      80.93;11561 B07680.85;13945 B07680.94;14359 B07680.87;12867 B07680.3;14515 B07680.4;1474\
      4 B07680.7;15167 B07680.8;14772 B07680.11;15218 B07680.12;15499 B07680.15;15667 B07680.1\
      6"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03186 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1120341) 67108864, degreeTerms% "03186 1;03195 \
    -1;06701 -1;08099 -1;10471 -1;11516 -1;10527 -1;11561 -1;13872 -1;14359 -1;12898 -1;14515 -1;1\
    4711 -1;15167 -1;14841 -1;15218 -1;15482 -1;15667 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03195 B07680.0;06701 B07680.17;08099 B07680.81;10471 B07680.82;11516 B07680.83;10527 B076\
      80.84;11561 B07680.85;13872 B07680.86;14359 B07680.87;12898 B07680.2;14515 B07680.4;1471\
      1 B07680.6;15167 B07680.8;14841 B07680.10;15218 B07680.12;15482 B07680.14;15667 B07680.1\
      6"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03186 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-942067) 33554432, degreeTerms% "03186 1;03189 -\
    1;08389 -1;10550 -1;10471 -1;11516 -1;11042 -1;13945 -1;13872 -1;14359 -1;11144 -1;14744 -1;14\
    711 -1;15167 -1;11817 -1;15499 -1;15482 -1;15667 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03189 B07680.0;08389 B07680.97;10471 B07680.82;10550 B07680.92;11516 B07680.83;11042 B076\
      80.98;13872 B07680.86;13945 B07680.94;14359 B07680.87;11144 B07680.5;14711 B07680.6;1474\
      4 B07680.7;15167 B07680.8;11817 B07680.13;15482 B07680.14;15499 B07680.15;15667 B07680.1\
      6"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03186 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-378997) 8388608, degreeTerms% "03186 1;0318\
    8 -1;08462 -1;10571 -1;10527 -1;11561 -1;11042 -1;13945 -1;13872 -1;14359 -1;11226 -1;1477\
    2 -1;14841 -1;15218 -1;11817 -1;15499 -1;15482 -1;15667 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03188 B07680.0;08462 B07680.102;10527 B07680.84;10571 B07680.93;11561 B07680.85;11042 B07680.9\
    8;13872 B07680.86;13945 B07680.94;14359 B07680.87;11226 B07680.114;14841 B07680.10;14772 B0768\
    0.11;15218 B07680.12;11817 B07680.13;15482 B07680.14;15499 B07680.15;15667 B07680.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03186 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-5312735) 67108864, degreeTerms% "03186 1;03187 \
    -1;09121 -1;12867 -1;12898 -1;14515 -1;11144 -1;14744 -1;14711 -1;15167 -1;11226 -1;14772 -1;1\
    4841 -1;15218 -1;11817 -1;15499 -1;15482 -1;15667 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03187 B07680.0;09121 B07680.116;12898 B07680.2;12867 B07680.3;14515 B07680.4;11144 B07680.5;14\
    711 B07680.6;14744 B07680.7;15167 B07680.8;11226 B07680.114;14841 B07680.10;14772 B07680.11;15\
    218 B07680.12;11817 B07680.13;15482 B07680.14;15499 B07680.15;15667 B07680.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-45761) 67108864, degreeTerms% "06722 1;0672\
    8 -1;16626 -1;17402 -1;18758 -1;19822 -1;18761 -1;19823 -1;23096 -1;23432 -1;22363 -1;2441\
    7 -1;26331 -1;27211 -1;26335 -1;27214 -1;30683 -1;31212 -1;25255 -1;25508 -1;28814 -1;2953\
    5 -1;28815 -1;29536 -1;31565 -1;31956 -1;32393 -1;32926 -1;33622 -1;34146 -1;33623 -1;3414\
    7 -1;34445 -1;34579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06728 B07680.17;16626 B07680.18;17402 B07680.19;18758 B07680.20;19822 B07680.21;18761 B07680.2\
    2;19823 B07680.23;23096 B07680.24;23432 B07680.25;22363 B07680.26;24417 B07680.103;26331 B0768\
    0.28;27211 B07680.29;26335 B07680.30;27214 B07680.99;30683 B07680.32;31212 B07680.33;25255 B07\
    680.34;25508 B07680.35;28814 B07680.36;29535 B07680.37;28815 B07680.38;29536 B07680.39;31565 B\
    07680.40;31956 B07680.41;32393 B07680.42;32926 B07680.43;33622 B07680.44;34146 B07680.45;3362\
    3 B07680.46;34147 B07680.47;34445 B07680.48;34579 B07680.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-608169) 16777216, degreeTerms% "06722 1;06727 -\
    1;17242 -1;17402 -1;19626 -1;19822 -1;19627 -1;19823 -1;23341 -1;23432 -1;24329 -1;24417 -1;27\
    066 -1;27211 -1;27069 -1;27214 -1;31162 -1;31212 -1;25435 -1;25508 -1;29379 -1;29535 -1;29380 \
    -1;29536 -1;31911 -1;31956 -1;32868 -1;32926 -1;34055 -1;34146 -1;34056 -1;34147 -1;34507 -1;3\
    4579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06727 B07680.17;17242 B07680.117;17402 B07680.19;19626 B07680.51;19822 B07680.21;19627 B07680.\
    52;19823 B07680.23;23341 B07680.53;23432 B07680.25;24329 B07680.54;24417 B07680.103;27066 B076\
    80.55;27211 B07680.29;27069 B07680.56;27214 B07680.99;31162 B07680.57;31212 B07680.33;25435 B0\
    7680.118;25508 B07680.35;29379 B07680.59;29535 B07680.37;29380 B07680.60;29536 B07680.39;3191\
    1 B07680.104;31956 B07680.41;32868 B07680.62;32926 B07680.43;34055 B07680.63;34146 B07680.45;3\
    4056 B07680.64;34147 B07680.47;34507 B07680.65;34579 B07680.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (137203) 16777216, degreeTerms% "06722 1;0672\
    6 -1;18486 -1;18758 -1;19626 -1;19822 -1;22821 -1;23096 -1;23341 -1;23432 -1;26119 -1;2633\
    1 -1;27066 -1;27211 -1;30641 -1;30683 -1;31162 -1;31212 -1;28682 -1;28814 -1;29379 -1;2953\
    5 -1;31527 -1;31565 -1;31911 -1;31956 -1;33544 -1;33622 -1;34055 -1;34146 -1;34407 -1;3444\
    5 -1;34507 -1;34579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06726 B07680.17;18486 B07680.66;18758 B07680.20;19626 B07680.51;19822 B07680.21;22821 B07680.6\
    7;23096 B07680.24;23341 B07680.53;23432 B07680.25;26119 B07680.68;26331 B07680.28;27066 B07680\
    .55;27211 B07680.29;30641 B07680.69;30683 B07680.32;31162 B07680.57;31212 B07680.33;28682 B076\
    80.70;28814 B07680.36;29379 B07680.59;29535 B07680.37;31527 B07680.105;31565 B07680.40;31911 B\
    07680.104;31956 B07680.41;33544 B07680.72;33622 B07680.44;34055 B07680.63;34146 B07680.45;3440\
    7 B07680.73;34445 B07680.48;34507 B07680.65;34579 B07680.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-138993) 16777216, degreeTerms% "06722 1;06725 -\
    1;18489 -1;18761 -1;19627 -1;19823 -1;22821 -1;23096 -1;23341 -1;23432 -1;26123 -1;26335 -1;27\
    069 -1;27214 -1;30641 -1;30683 -1;31162 -1;31212 -1;28683 -1;28815 -1;29380 -1;29536 -1;31527 \
    -1;31565 -1;31911 -1;31956 -1;33545 -1;33623 -1;34056 -1;34147 -1;34407 -1;34445 -1;34507 -1;3\
    4579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06725 B07680.17;18489 B07680.74;18761 B07680.22;19627 B07680.52;19823 B07680.23;22821 B07680.6\
    7;23096 B07680.24;23341 B07680.53;23432 B07680.25;26123 B07680.75;26335 B07680.30;27069 B07680\
    .56;27214 B07680.99;30641 B07680.69;30683 B07680.32;31162 B07680.57;31212 B07680.33;28683 B076\
    80.76;28815 B07680.38;29380 B07680.60;29536 B07680.39;31527 B07680.105;31565 B07680.40;31911 B\
    07680.104;31956 B07680.41;33545 B07680.77;33623 B07680.46;34056 B07680.64;34147 B07680.47;3440\
    7 B07680.73;34445 B07680.48;34507 B07680.65;34579 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (35233) 4194304, degreeTerms% "06722 1;06724 \
    -1;21932 -1;22363 -1;24329 -1;24417 -1;26119 -1;26331 -1;27066 -1;27211 -1;26123 -1;26335 \
    -1;27069 -1;27214 -1;30641 -1;30683 -1;31162 -1;31212 -1;32345 -1;32393 -1;32868 -1;32926 \
    -1;33544 -1;33622 -1;34055 -1;34146 -1;33545 -1;33623 -1;34056 -1;34147 -1;34407 -1;34445 \
    -1;34507 -1;34579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06724 B07680.17;21932 B07680.78;22363 B07680.26;24329 B07680.54;24417 B07680.103;26119 B07680.\
    68;26331 B07680.28;27066 B07680.55;27211 B07680.29;26123 B07680.75;26335 B07680.30;27069 B0768\
    0.56;27214 B07680.99;30641 B07680.69;30683 B07680.32;31162 B07680.57;31212 B07680.33;32345 B07\
    680.79;32393 B07680.42;32868 B07680.62;32926 B07680.43;33544 B07680.72;33622 B07680.44;34055 B\
    07680.63;34146 B07680.45;33545 B07680.77;33623 B07680.46;34056 B07680.64;34147 B07680.47;3440\
    7 B07680.73;34445 B07680.48;34507 B07680.65;34579 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (12765) 16777216, degreeTerms% "06722 1;0672\
    3 -1;25071 -1;25255 -1;25435 -1;25508 -1;28682 -1;28814 -1;29379 -1;29535 -1;28683 -1;2881\
    5 -1;29380 -1;29536 -1;31527 -1;31565 -1;31911 -1;31956 -1;32345 -1;32393 -1;32868 -1;3292\
    6 -1;33544 -1;33622 -1;34055 -1;34146 -1;33545 -1;33623 -1;34056 -1;34147 -1;34407 -1;3444\
    5 -1;34507 -1;34579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06723 B07680.17;25071 B07680.80;25255 B07680.34;25435 B07680.118;25508 B07680.35;28682 B07680.\
    70;28814 B07680.36;29379 B07680.59;29535 B07680.37;28683 B07680.76;28815 B07680.38;29380 B0768\
    0.60;29536 B07680.39;31527 B07680.105;31565 B07680.40;31911 B07680.104;31956 B07680.41;32345 B\
    07680.79;32393 B07680.42;32868 B07680.62;32926 B07680.43;33544 B07680.72;33622 B07680.44;3405\
    5 B07680.63;34146 B07680.45;33545 B07680.77;33623 B07680.46;34056 B07680.64;34147 B07680.47;34\
    407 B07680.73;34445 B07680.48;34507 B07680.65;34579 B07680.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03241 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2736503) 67108864, degreeTerms% "03241 1;0\
    3244 -1;06734 -1;08122 -1;10578 -2;11587 -2;13951 -1;14382 -1;12854 -1;14511 -1;14765 -2;1\
    5214 -2;15505 -1;15686 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03244 B07680.0;06734 B07680.91;08122 B07680.81;10578 B07680.92;11587 B07680.83;10578 B076\
      80.93;11587 B07680.85;13951 B07680.94;14382 B07680.87;12854 B07680.3;14511 B07680.101;14\
      765 B07680.119;15214 B07680.8;14765 B07680.11;15214 B07680.89;15505 B07680.120;15686 B07\
      680.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03241 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1527285) 33554432, degreeTerms% "03241 1;0\
    3245 -1;06733 -1;08122 -1;10576 -2;11587 -2;13950 -1;14382 -1;12852 -1;14511 -1;14763 -2;1\
    5214 -2;15503 -1;15686 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03245 B07680.0;06733 B07680.17;08122 B07680.81;10576 B07680.82;11587 B07680.83;10576 B076\
      80.84;11587 B07680.85;13950 B07680.86;14382 B07680.87;12852 B07680.2;14511 B07680.101;14\
      763 B07680.88;15214 B07680.8;14763 B07680.10;15214 B07680.89;15503 B07680.90;15686 B0768\
      0.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03241 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-900331) 33554432, degreeTerms% "03241 1;03243 \
    -1;08476 -1;10578 -1;10576 -1;11587 -1;11073 -1;13951 -1;13950 -1;14382 -1;11205 -1;14765 -1;1\
    4763 -1;15214 -1;11829 -1;15505 -1;15503 -1;15686 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03243 B07680.96;08476 B07680.97;10576 B07680.82;10578 B07680.92;11587 B07680.83;11073 B07680.9\
    8;13950 B07680.86;13951 B07680.94;14382 B07680.87;11205 B07680.5;14763 B07680.88;14765 B07680.\
    119;15214 B07680.8;11829 B07680.13;15503 B07680.90;15505 B07680.120;15686 B07680.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-900331) 33554432, degreeTerms% "03241 1;03243 \
    -1;08476 -1;10578 -1;10576 -1;11587 -1;11073 -1;13951 -1;13950 -1;14382 -1;11205 -1;14765 -1;1\
    4763 -1;15214 -1;11829 -1;15505 -1;15503 -1;15686 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03241 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-166011) 67108864, degreeTerms% "03241 1;03242 \
    -1;09096 -1;12854 -1;12852 -1;14511 -1;11205 -2;14765 -2;14763 -2;15214 -2;11829 -1;15505 -1;1\
    5503 -1;15686 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03242 B07680.0;09096 B07680.1;12852 B07680.2;12854 B07680.3;14511 B07680.101;11205 B07680.5;14\
    763 B07680.88;14765 B07680.119;15214 B07680.8;11205 B07680.9;14763 B07680.10;14765 B07680.11;1\
    5214 B07680.89;11829 B07680.13;15503 B07680.90;15505 B07680.120;15686 B07680.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07776
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07792


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06729 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1991181) 33554432, degreeTerms% "06729 1;06734 \
    -1;16627 -1;17403 -1;18762 -2;19824 -2;23097 -1;23433 -1;22361 -1;24416 -1;26334 -2;27213 -2;3\
    0684 -1;31213 -1;25256 -1;25509 -1;28816 -2;29537 -2;31566 -1;31957 -1;32394 -1;32927 -1;3362\
    4 -2;34148 -2;34446 -1;34580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06734 B07680.17;16627 B07680.18;17403 B07680.19;18762 B07680.20;19824 B07680.21;18762 B07680.2\
    2;19824 B07680.23;23097 B07680.24;23433 B07680.25;22361 B07680.26;24416 B07680.103;26334 B0768\
    0.28;27213 B07680.29;26334 B07680.30;27213 B07680.99;30684 B07680.32;31213 B07680.33;25256 B07\
    680.34;25509 B07680.35;28816 B07680.36;29537 B07680.37;28816 B07680.38;29537 B07680.39;31566 B\
    07680.40;31957 B07680.41;32394 B07680.42;32927 B07680.43;33624 B07680.44;34148 B07680.45;3362\
    4 B07680.46;34148 B07680.47;34446 B07680.48;34580 B07680.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06729 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-814661) 33554432, degreeTerms% "06729 1;06733 -\
    1;17247 -1;17403 -1;19629 -2;19824 -2;23343 -1;23433 -1;24328 -1;24416 -1;27068 -2;27213 -2;31\
    163 -1;31213 -1;25445 -1;25509 -1;29381 -2;29537 -2;31912 -1;31957 -1;32869 -1;32927 -1;34057 \
    -2;34148 -2;34508 -1;34580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06733 B07680.17;17247 B07680.50;17403 B07680.19;19629 B07680.51;19824 B07680.21;19629 B07680.5\
    2;19824 B07680.23;23343 B07680.53;23433 B07680.25;24328 B07680.54;24416 B07680.103;27068 B0768\
    0.55;27213 B07680.29;27068 B07680.56;27213 B07680.99;31163 B07680.57;31213 B07680.33;25445 B07\
    680.58;25509 B07680.35;29381 B07680.59;29537 B07680.37;29381 B07680.60;29537 B07680.39;31912 B\
    07680.104;31957 B07680.41;32869 B07680.62;32927 B07680.43;34057 B07680.63;34148 B07680.45;3405\
    7 B07680.64;34148 B07680.47;34508 B07680.65;34580 B07680.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06729 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (262109) 33554432, degreeTerms% "06729 1;0673\
    2 -1;18490 -1;18762 -1;19629 -1;19824 -1;22822 -1;23097 -1;23343 -1;23433 -1;26122 -1;2633\
    4 -1;27068 -1;27213 -1;30642 -1;30684 -1;31163 -1;31213 -1;28684 -1;28816 -1;29381 -1;2953\
    7 -1;31528 -1;31566 -1;31912 -1;31957 -1;33546 -1;33624 -1;34057 -1;34148 -1;34408 -1;3444\
    6 -1;34508 -1;34580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06732 B07680.100;18490 B07680.66;18762 B07680.20;19629 B07680.51;19824 B07680.21;22822 B07680.\
    67;23097 B07680.24;23343 B07680.53;23433 B07680.25;26122 B07680.68;26334 B07680.28;27068 B0768\
    0.55;27213 B07680.29;30642 B07680.69;30684 B07680.32;31163 B07680.57;31213 B07680.33;28684 B07\
    680.70;28816 B07680.36;29381 B07680.59;29537 B07680.37;31528 B07680.105;31566 B07680.40;31912 \
    B07680.104;31957 B07680.41;33546 B07680.72;33624 B07680.44;34057 B07680.63;34148 B07680.45;344\
    08 B07680.73;34446 B07680.48;34508 B07680.65;34580 B07680.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (262109) 33554432, degreeTerms% "06729 1;0673\
    2 -1;18490 -1;18762 -1;19629 -1;19824 -1;22822 -1;23097 -1;23343 -1;23433 -1;26122 -1;2633\
    4 -1;27068 -1;27213 -1;30642 -1;30684 -1;31163 -1;31213 -1;28684 -1;28816 -1;29381 -1;2953\
    7 -1;31528 -1;31566 -1;31912 -1;31957 -1;33546 -1;33624 -1;34057 -1;34148 -1;34408 -1;3444\
    6 -1;34508 -1;34580 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06729 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-106957) 16777216, degreeTerms% "06729 1;06731 -\
    1;21930 -1;22361 -1;24328 -1;24416 -1;26122 -2;26334 -2;27068 -2;27213 -2;30642 -1;30684 -1;31\
    163 -1;31213 -1;32346 -1;32394 -1;32869 -1;32927 -1;33546 -2;33624 -2;34057 -2;34148 -2;34408 \
    -1;34446 -1;34508 -1;34580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06731 B07680.17;21930 B07680.78;22361 B07680.26;24328 B07680.54;24416 B07680.103;26122 B07680.\
    68;26334 B07680.28;27068 B07680.55;27213 B07680.29;26122 B07680.75;26334 B07680.30;27068 B0768\
    0.56;27213 B07680.99;30642 B07680.69;30684 B07680.32;31163 B07680.57;31213 B07680.33;32346 B07\
    680.79;32394 B07680.42;32869 B07680.62;32927 B07680.43;33546 B07680.72;33624 B07680.44;34057 B\
    07680.63;34148 B07680.45;33546 B07680.77;33624 B07680.46;34057 B07680.64;34148 B07680.47;3440\
    8 B07680.73;34446 B07680.48;34508 B07680.65;34580 B07680.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06729 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1421939) 67108864, degreeTerms% "06729 1;06730 \
    -1;25072 -1;25256 -1;25445 -1;25509 -1;28684 -2;28816 -2;29381 -2;29537 -2;31528 -1;31566 -1;3\
    1912 -1;31957 -1;32346 -1;32394 -1;32869 -1;32927 -1;33546 -2;33624 -2;34057 -2;34148 -2;3440\
    8 -1;34446 -1;34508 -1;34580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06730 B07680.17;25072 B07680.80;25256 B07680.34;25445 B07680.58;25509 B07680.35;28684 B07680.7\
    0;28816 B07680.36;29381 B07680.59;29537 B07680.37;28684 B07680.76;28816 B07680.38;29381 B07680\
    .60;29537 B07680.39;31528 B07680.105;31566 B07680.40;31912 B07680.104;31957 B07680.41;32346 B0\
    7680.79;32394 B07680.42;32869 B07680.62;32927 B07680.43;33546 B07680.72;33624 B07680.44;34057 \
    B07680.63;34148 B07680.45;33546 B07680.77;33624 B07680.46;34057 B07680.64;34148 B07680.47;3440\
    8 B07680.73;34446 B07680.48;34508 B07680.65;34580 B07680.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03257 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3452763) 67108864, degreeTerms% "03257 1;03261 \
    -1;06740 -1;08132 -1;10557 -2;11594 -2;13957 -1;14388 -1;12873 -1;14531 -1;14758 -2;15232 -2;1\
    5443 -1;15692 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03261 B07680.0;06740 B07680.17;08132 B07680.81;10557 B07680.82;11594 B07680.83;10557 B076\
      80.84;11594 B07680.85;13957 B07680.86;14388 B07680.87;12873 B07680.2;14531 B07680.101;14\
      758 B07680.88;15232 B07680.8;14758 B07680.10;15232 B07680.89;15443 B07680.14;15692 B0768\
      0.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03257 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-436165) 16777216, degreeTerms% "03257 1;03260 -\
    1;06803 -1;08132 -1;10681 -2;11594 -2;14016 -1;14388 -1;12982 -1;14531 -1;14808 -2;15232 -2;15\
    447 -1;15692 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03260 B07680.0;06803 B07680.91;08132 B07680.81;10681 B07680.92;11594 B07680.83;10681 B076\
      80.93;11594 B07680.85;14016 B07680.94;14388 B07680.87;12982 B07680.3;14531 B07680.101;14\
      808 B07680.7;15232 B07680.8;14808 B07680.95;15232 B07680.89;15447 B07680.15;15692 B07680\
      .16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03257 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-194225) 16777216, degreeTerms% "03257 1;03259 -\
    1;08416 -1;10557 -1;10681 -1;11594 -1;10992 -1;13957 -1;14016 -1;14388 -1;11098 -1;14758 -1;14\
    808 -1;15232 -1;11784 -1;15443 -1;15447 -1;15692 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03259 B07680.96;08416 B07680.97;10557 B07680.82;10681 B07680.92;11594 B07680.83;10992 B07680.9\
    8;13957 B07680.86;14016 B07680.94;14388 B07680.87;11098 B07680.5;14758 B07680.88;14808 B07680.\
    7;15232 B07680.8;11784 B07680.13;15443 B07680.14;15447 B07680.15;15692 B07680.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-194225) 16777216, degreeTerms% "03257 1;03259 -\
    1;08416 -1;10557 -1;10681 -1;11594 -1;10992 -1;13957 -1;14016 -1;14388 -1;11098 -1;14758 -1;14\
    808 -1;15232 -1;11784 -1;15443 -1;15447 -1;15692 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03257 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-819865) 16777216, degreeTerms% "03257 1;03258 \
    -1;09108 -1;12873 -1;12982 -1;14531 -1;11098 -2;14758 -2;14808 -2;15232 -2;11784 -1;15443 -1;1\
    5447 -1;15692 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03258 B07680.0;09108 B07680.1;12873 B07680.2;12982 B07680.3;14531 B07680.101;11098 B07680.5;14\
    758 B07680.88;14808 B07680.7;15232 B07680.8;11098 B07680.9;14758 B07680.10;14808 B07680.95;152\
    32 B07680.89;11784 B07680.13;15443 B07680.14;15447 B07680.15;15692 B07680.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06735 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-341963) 16777216, degreeTerms% "06735 1;06740 \
    -1;16628 -1;17405 -1;18759 -2;19825 -2;23098 -1;23434 -1;22364 -1;24420 -1;26333 -2;27216 -2;3\
    0685 -1;31214 -1;25258 -1;25511 -1;28819 -2;29540 -2;31567 -1;31958 -1;32395 -1;32928 -1;3362\
    5 -2;34149 -2;34447 -1;34581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06740 B07680.17;16628 B07680.18;17405 B07680.19;18759 B07680.20;19825 B07680.21;18759 B07680.2\
    2;19825 B07680.23;23098 B07680.24;23434 B07680.25;22364 B07680.26;24420 B07680.103;26333 B0768\
    0.28;27216 B07680.29;26333 B07680.30;27216 B07680.99;30685 B07680.32;31214 B07680.33;25258 B07\
    680.34;25511 B07680.35;28819 B07680.36;29540 B07680.37;28819 B07680.38;29540 B07680.39;31567 B\
    07680.40;31958 B07680.41;32395 B07680.42;32928 B07680.43;33625 B07680.44;34149 B07680.45;3362\
    5 B07680.46;34149 B07680.47;34447 B07680.48;34581 B07680.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06735 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (355285) 33554432, degreeTerms% "06735 1;06739 -\
    1;17249 -1;17405 -1;19630 -2;19825 -2;23344 -1;23434 -1;24332 -1;24420 -1;27071 -2;27216 -2;31\
    164 -1;31214 -1;25447 -1;25511 -1;29384 -2;29540 -2;31913 -1;31958 -1;32870 -1;32928 -1;34058 \
    -2;34149 -2;34509 -1;34581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06739 B07680.17;17249 B07680.50;17405 B07680.19;19630 B07680.51;19825 B07680.21;19630 B07680.5\
    2;19825 B07680.23;23344 B07680.53;23434 B07680.25;24332 B07680.54;24420 B07680.103;27071 B0768\
    0.55;27216 B07680.29;27071 B07680.56;27216 B07680.99;31164 B07680.57;31214 B07680.33;25447 B07\
    680.58;25511 B07680.35;29384 B07680.59;29540 B07680.37;29384 B07680.60;29540 B07680.39;31913 B\
    07680.104;31958 B07680.41;32870 B07680.62;32928 B07680.43;34058 B07680.63;34149 B07680.45;3405\
    8 B07680.64;34149 B07680.47;34509 B07680.65;34581 B07680.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06735 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-97855) 8388608, degreeTerms% "06735 1;0673\
    8 -1;18487 -1;18759 -1;19630 -1;19825 -1;22823 -1;23098 -1;23344 -1;23434 -1;26121 -1;2633\
    3 -1;27071 -1;27216 -1;30643 -1;30685 -1;31164 -1;31214 -1;28687 -1;28819 -1;29384 -1;2954\
    0 -1;31529 -1;31567 -1;31913 -1;31958 -1;33547 -1;33625 -1;34058 -1;34149 -1;34409 -1;3444\
    7 -1;34509 -1;34581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06738 B07680.100;18487 B07680.66;18759 B07680.20;19630 B07680.51;19825 B07680.21;22823 B07680.\
    67;23098 B07680.24;23344 B07680.53;23434 B07680.25;26121 B07680.68;26333 B07680.28;27071 B0768\
    0.55;27216 B07680.29;30643 B07680.69;30685 B07680.32;31164 B07680.57;31214 B07680.33;28687 B07\
    680.70;28819 B07680.36;29384 B07680.59;29540 B07680.37;31529 B07680.105;31567 B07680.40;31913 \
    B07680.104;31958 B07680.41;33547 B07680.72;33625 B07680.44;34058 B07680.63;34149 B07680.45;344\
    09 B07680.73;34447 B07680.48;34509 B07680.65;34581 B07680.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-97855) 8388608, degreeTerms% "06735 1;0673\
    8 -1;18487 -1;18759 -1;19630 -1;19825 -1;22823 -1;23098 -1;23344 -1;23434 -1;26121 -1;2633\
    3 -1;27071 -1;27216 -1;30643 -1;30685 -1;31164 -1;31214 -1;28687 -1;28819 -1;29384 -1;2954\
    0 -1;31529 -1;31567 -1;31913 -1;31958 -1;33547 -1;33625 -1;34058 -1;34149 -1;34409 -1;3444\
    7 -1;34509 -1;34581 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06735 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-23855) 2097152, degreeTerms% "06735 1;0673\
    7 -1;21933 -1;22364 -1;24332 -1;24420 -1;26121 -2;26333 -2;27071 -2;27216 -2;30643 -1;3068\
    5 -1;31164 -1;31214 -1;32347 -1;32395 -1;32870 -1;32928 -1;33547 -2;33625 -2;34058 -2;3414\
    9 -2;34409 -1;34447 -1;34509 -1;34581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06737 B07680.17;21933 B07680.78;22364 B07680.26;24332 B07680.54;24420 B07680.103;26121 B07680.\
    68;26333 B07680.28;27071 B07680.55;27216 B07680.29;26121 B07680.75;26333 B07680.30;27071 B0768\
    0.56;27216 B07680.99;30643 B07680.69;30685 B07680.32;31164 B07680.57;31214 B07680.33;32347 B07\
    680.79;32395 B07680.42;32870 B07680.62;32928 B07680.43;33547 B07680.72;33625 B07680.44;34058 B\
    07680.63;34149 B07680.45;33547 B07680.77;33625 B07680.46;34058 B07680.64;34149 B07680.47;3440\
    9 B07680.73;34447 B07680.48;34509 B07680.65;34581 B07680.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07792
end
end

/- ENReplay.Batches.Degree.B0122 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07808


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06735 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-727643) 33554432, degreeTerms% "06735 1;06736 -\
    1;25074 -1;25258 -1;25447 -1;25511 -1;28687 -2;28819 -2;29384 -2;29540 -2;31529 -1;31567 -1;31\
    913 -1;31958 -1;32347 -1;32395 -1;32870 -1;32928 -1;33547 -2;33625 -2;34058 -2;34149 -2;34409 \
    -1;34447 -1;34509 -1;34581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06736 B07680.17;25074 B07680.80;25258 B07680.34;25447 B07680.58;25511 B07680.35;28687 B07680.7\
    0;28819 B07680.36;29384 B07680.59;29540 B07680.37;28687 B07680.76;28819 B07680.38;29384 B07680\
    .60;29540 B07680.39;31529 B07680.105;31567 B07680.40;31913 B07680.104;31958 B07680.41;32347 B0\
    7680.79;32395 B07680.42;32870 B07680.62;32928 B07680.43;33547 B07680.72;33625 B07680.44;34058 \
    B07680.63;34149 B07680.45;33547 B07680.77;33625 B07680.46;34058 B07680.64;34149 B07680.47;3440\
    9 B07680.73;34447 B07680.48;34509 B07680.65;34581 B07680.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06741 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (248379) 16777216, degreeTerms% "06741 1;0674\
    6 -1;16629 -1;17406 -1;18770 -2;19826 -2;23100 -1;23435 -1;22380 -1;24421 -1;26354 -2;2721\
    8 -2;30686 -1;31215 -1;25238 -1;25499 -1;28805 -2;29524 -2;31568 -1;31959 -1;32396 -1;3292\
    9 -1;33626 -2;34150 -2;34448 -1;34582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06746 B07680.17;16629 B07680.18;17406 B07680.19;18770 B07680.20;19826 B07680.21;18770 B07680.2\
    2;19826 B07680.23;23100 B07680.24;23435 B07680.25;22380 B07680.26;24421 B07680.103;26354 B0768\
    0.28;27218 B07680.29;26354 B07680.30;27218 B07680.99;30686 B07680.32;31215 B07680.33;25238 B07\
    680.34;25499 B07680.35;28805 B07680.36;29524 B07680.37;28805 B07680.38;29524 B07680.39;31568 B\
    07680.40;31959 B07680.41;32396 B07680.42;32929 B07680.43;33626 B07680.44;34150 B07680.45;3362\
    6 B07680.46;34150 B07680.47;34448 B07680.48;34582 B07680.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06741 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3465995) 67108864, degreeTerms% "06741 1;06745 \
    -1;17250 -1;17406 -1;19632 -2;19826 -2;23346 -1;23435 -1;24342 -1;24421 -1;27082 -2;27218 -2;3\
    1165 -1;31215 -1;25438 -1;25499 -1;29368 -2;29524 -2;31906 -1;31959 -1;32871 -1;32929 -1;3405\
    9 -2;34150 -2;34510 -1;34582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06745 B07680.17;17250 B07680.50;17406 B07680.19;19632 B07680.51;19826 B07680.21;19632 B07680.5\
    2;19826 B07680.23;23346 B07680.53;23435 B07680.25;24342 B07680.54;24421 B07680.103;27082 B0768\
    0.55;27218 B07680.29;27082 B07680.56;27218 B07680.99;31165 B07680.57;31215 B07680.33;25438 B07\
    680.58;25499 B07680.35;29368 B07680.59;29524 B07680.37;29368 B07680.60;29524 B07680.39;31906 B\
    07680.61;31959 B07680.41;32871 B07680.62;32929 B07680.43;34059 B07680.63;34150 B07680.45;3405\
    9 B07680.64;34150 B07680.47;34510 B07680.65;34582 B07680.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06741 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (67671) 8388608, degreeTerms% "06741 1;06744 \
    -1;18491 -1;18770 -1;19632 -1;19826 -1;22825 -1;23100 -1;23346 -1;23435 -1;26133 -1;26354 \
    -1;27082 -1;27218 -1;30644 -1;30686 -1;31165 -1;31215 -1;28673 -1;28805 -1;29368 -1;29524 \
    -1;31523 -1;31568 -1;31906 -1;31959 -1;33548 -1;33626 -1;34059 -1;34150 -1;34410 -1;34448 \
    -1;34510 -1;34582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06744 B07680.100;18491 B07680.66;18770 B07680.20;19632 B07680.51;19826 B07680.21;22825 B07680.\
    67;23100 B07680.24;23346 B07680.53;23435 B07680.25;26133 B07680.68;26354 B07680.28;27082 B0768\
    0.55;27218 B07680.29;30644 B07680.69;30686 B07680.32;31165 B07680.57;31215 B07680.33;28673 B07\
    680.70;28805 B07680.36;29368 B07680.59;29524 B07680.37;31523 B07680.71;31568 B07680.40;31906 B\
    07680.61;31959 B07680.41;33548 B07680.72;33626 B07680.44;34059 B07680.63;34150 B07680.45;3441\
    0 B07680.73;34448 B07680.48;34510 B07680.65;34582 B07680.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (67671) 8388608, degreeTerms% "06741 1;06744 \
    -1;18491 -1;18770 -1;19632 -1;19826 -1;22825 -1;23100 -1;23346 -1;23435 -1;26133 -1;26354 \
    -1;27082 -1;27218 -1;30644 -1;30686 -1;31165 -1;31215 -1;28673 -1;28805 -1;29368 -1;29524 \
    -1;31523 -1;31568 -1;31906 -1;31959 -1;33548 -1;33626 -1;34059 -1;34150 -1;34410 -1;34448 \
    -1;34510 -1;34582 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06741 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-404333) 8388608, degreeTerms% "06741 1;0674\
    3 -1;21942 -1;22380 -1;24342 -1;24421 -1;26133 -2;26354 -2;27082 -2;27218 -2;30644 -1;3068\
    6 -1;31165 -1;31215 -1;32348 -1;32396 -1;32871 -1;32929 -1;33548 -2;33626 -2;34059 -2;3415\
    0 -2;34410 -1;34448 -1;34510 -1;34582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06743 B07680.17;21942 B07680.78;22380 B07680.26;24342 B07680.54;24421 B07680.103;26133 B07680.\
    68;26354 B07680.28;27082 B07680.55;27218 B07680.29;26133 B07680.75;26354 B07680.30;27082 B0768\
    0.56;27218 B07680.99;30644 B07680.69;30686 B07680.32;31165 B07680.57;31215 B07680.33;32348 B07\
    680.79;32396 B07680.42;32871 B07680.62;32929 B07680.43;33548 B07680.72;33626 B07680.44;34059 B\
    07680.63;34150 B07680.45;33548 B07680.77;33626 B07680.46;34059 B07680.64;34150 B07680.47;3441\
    0 B07680.73;34448 B07680.48;34510 B07680.65;34582 B07680.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06741 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4408891) 67108864, degreeTerms% "06741 1;06742 \
    -1;25055 -1;25238 -1;25438 -1;25499 -1;28673 -2;28805 -2;29368 -2;29524 -2;31523 -1;31568 -1;3\
    1906 -1;31959 -1;32348 -1;32396 -1;32871 -1;32929 -1;33548 -2;33626 -2;34059 -2;34150 -2;3441\
    0 -1;34448 -1;34510 -1;34582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06742 B07680.17;25055 B07680.80;25238 B07680.34;25438 B07680.58;25499 B07680.35;28673 B07680.7\
    0;28805 B07680.36;29368 B07680.59;29524 B07680.37;28673 B07680.76;28805 B07680.38;29368 B07680\
    .60;29524 B07680.39;31523 B07680.71;31568 B07680.40;31906 B07680.61;31959 B07680.41;32348 B076\
    80.79;32396 B07680.42;32871 B07680.62;32929 B07680.43;33548 B07680.72;33626 B07680.44;34059 B0\
    7680.63;34150 B07680.45;33548 B07680.77;33626 B07680.46;34059 B07680.64;34150 B07680.47;34410 \
    B07680.73;34448 B07680.48;34510 B07680.65;34582 B07680.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06747 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-149515) 16777216, degreeTerms% "06747 1;06753 -\
    1;16631 -1;17407 -1;18771 -1;19827 -1;18774 -1;19828 -1;23101 -1;23436 -1;22383 -1;24422 -1;26\
    355 -1;27219 -1;26359 -1;27220 -1;30689 -1;31219 -1;25242 -1;25502 -1;28807 -1;29527 -1;28808 \
    -1;29528 -1;31571 -1;31963 -1;32399 -1;32933 -1;33630 -1;34155 -1;33631 -1;34156 -1;34450 -1;3\
    4583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06753 B07680.17;16631 B07680.18;17407 B07680.19;18771 B07680.20;19827 B07680.21;18774 B07680.2\
    2;19828 B07680.23;23101 B07680.24;23436 B07680.25;22383 B07680.26;24422 B07680.27;26355 B07680\
    .28;27219 B07680.29;26359 B07680.30;27220 B07680.31;30689 B07680.32;31219 B07680.33;25242 B076\
    80.34;25502 B07680.35;28807 B07680.36;29527 B07680.37;28808 B07680.38;29528 B07680.39;31571 B0\
    7680.40;31963 B07680.41;32399 B07680.42;32933 B07680.43;33630 B07680.44;34155 B07680.45;33631 \
    B07680.46;34156 B07680.47;34450 B07680.48;34583 B07680.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06747 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-828905) 67108864, degreeTerms% "06747 1;06752 -\
    1;17243 -1;17407 -1;19633 -1;19827 -1;19634 -1;19828 -1;23347 -1;23436 -1;24344 -1;24422 -1;27\
    083 -1;27219 -1;27086 -1;27220 -1;31167 -1;31219 -1;25432 -1;25502 -1;29371 -1;29527 -1;29372 \
    -1;29528 -1;31909 -1;31963 -1;32875 -1;32933 -1;34064 -1;34155 -1;34065 -1;34156 -1;34511 -1;3\
    4583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06752 B07680.17;17243 B07680.117;17407 B07680.19;19633 B07680.51;19827 B07680.21;19634 B07680.\
    52;19828 B07680.23;23347 B07680.53;23436 B07680.25;24344 B07680.54;24422 B07680.27;27083 B0768\
    0.55;27219 B07680.29;27086 B07680.56;27220 B07680.31;31167 B07680.57;31219 B07680.33;25432 B07\
    680.118;25502 B07680.35;29371 B07680.59;29527 B07680.37;29372 B07680.60;29528 B07680.39;31909 \
    B07680.61;31963 B07680.41;32875 B07680.62;32933 B07680.43;34064 B07680.63;34155 B07680.45;3406\
    5 B07680.64;34156 B07680.47;34511 B07680.65;34583 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06747 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1357463) 33554432, degreeTerms% "06747 1;06751 -\
    1;18492 -1;18771 -1;19633 -1;19827 -1;22826 -1;23101 -1;23347 -1;23436 -1;26134 -1;26355 -1;27\
    083 -1;27219 -1;30645 -1;30689 -1;31167 -1;31219 -1;28675 -1;28807 -1;29371 -1;29527 -1;31525 \
    -1;31571 -1;31909 -1;31963 -1;33552 -1;33630 -1;34064 -1;34155 -1;34412 -1;34450 -1;34511 -1;3\
    4583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06751 B07680.17;18492 B07680.66;18771 B07680.20;19633 B07680.51;19827 B07680.21;22826 B07680.6\
    7;23101 B07680.24;23347 B07680.53;23436 B07680.25;26134 B07680.68;26355 B07680.28;27083 B07680\
    .55;27219 B07680.29;30645 B07680.69;30689 B07680.32;31167 B07680.57;31219 B07680.33;28675 B076\
    80.70;28807 B07680.36;29371 B07680.59;29527 B07680.37;31525 B07680.71;31571 B07680.40;31909 B0\
    7680.61;31963 B07680.41;33552 B07680.72;33630 B07680.44;34064 B07680.63;34155 B07680.45;34412 \
    B07680.73;34450 B07680.48;34511 B07680.65;34583 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06747 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (115237) 67108864, degreeTerms% "06747 1;06750 -\
    1;18495 -1;18774 -1;19634 -1;19828 -1;22826 -1;23101 -1;23347 -1;23436 -1;26138 -1;26359 -1;27\
    086 -1;27220 -1;30645 -1;30689 -1;31167 -1;31219 -1;28676 -1;28808 -1;29372 -1;29528 -1;31525 \
    -1;31571 -1;31909 -1;31963 -1;33553 -1;33631 -1;34065 -1;34156 -1;34412 -1;34450 -1;34511 -1;3\
    4583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06750 B07680.17;18495 B07680.74;18774 B07680.22;19634 B07680.52;19828 B07680.23;22826 B07680.6\
    7;23101 B07680.24;23347 B07680.53;23436 B07680.25;26138 B07680.75;26359 B07680.30;27086 B07680\
    .56;27220 B07680.31;30645 B07680.69;30689 B07680.32;31167 B07680.57;31219 B07680.33;28676 B076\
    80.76;28808 B07680.38;29372 B07680.60;29528 B07680.39;31525 B07680.71;31571 B07680.40;31909 B0\
    7680.61;31963 B07680.41;33553 B07680.77;33631 B07680.46;34065 B07680.64;34156 B07680.47;34412 \
    B07680.73;34450 B07680.48;34511 B07680.65;34583 B07680.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06747 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-299175) 16777216, degreeTerms% "06747 1;06\
    749 -1;21945 -1;22383 -1;24344 -1;24422 -1;26134 -1;26355 -1;27083 -1;27219 -1;26138 -1;26\
    359 -1;27086 -1;27220 -1;30645 -1;30689 -1;31167 -1;31219 -1;32351 -1;32399 -1;32875 -1;32\
    933 -1;33552 -1;33630 -1;34064 -1;34155 -1;33553 -1;33631 -1;34065 -1;34156 -1;34412 -1;34\
    450 -1;34511 -1;34583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06749 B07680.17;21945 B07680.78;22383 B07680.26;24344 B07680.54;24422 B07680.27;26134 B07680.6\
    8;26355 B07680.28;27083 B07680.55;27219 B07680.29;26138 B07680.75;26359 B07680.30;27086 B07680\
    .56;27220 B07680.31;30645 B07680.69;30689 B07680.32;31167 B07680.57;31219 B07680.33;32351 B076\
    80.79;32399 B07680.42;32875 B07680.62;32933 B07680.43;33552 B07680.72;33630 B07680.44;34064 B0\
    7680.63;34155 B07680.45;33553 B07680.77;33631 B07680.46;34065 B07680.64;34156 B07680.47;34412 \
    B07680.73;34450 B07680.48;34511 B07680.65;34583 B07680.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06747 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (3274877) 67108864, degreeTerms% "06747 1;06\
    748 -1;25058 -1;25242 -1;25432 -1;25502 -1;28675 -1;28807 -1;29371 -1;29527 -1;28676 -1;28\
    808 -1;29372 -1;29528 -1;31525 -1;31571 -1;31909 -1;31963 -1;32351 -1;32399 -1;32875 -1;32\
    933 -1;33552 -1;33630 -1;34064 -1;34155 -1;33553 -1;33631 -1;34065 -1;34156 -1;34412 -1;34\
    450 -1;34511 -1;34583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06748 B07680.17;25058 B07680.80;25242 B07680.34;25432 B07680.118;25502 B07680.35;28675 B07680.\
    70;28807 B07680.36;29371 B07680.59;29527 B07680.37;28676 B07680.76;28808 B07680.38;29372 B0768\
    0.60;29528 B07680.39;31525 B07680.71;31571 B07680.40;31909 B07680.61;31963 B07680.41;32351 B07\
    680.79;32399 B07680.42;32875 B07680.62;32933 B07680.43;33552 B07680.72;33630 B07680.44;34064 B\
    07680.63;34155 B07680.45;33553 B07680.77;33631 B07680.46;34065 B07680.64;34156 B07680.47;3441\
    2 B07680.73;34450 B07680.48;34511 B07680.65;34583 B07680.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06754 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (128715) 16777216, degreeTerms% "06754 1;06759 -\
    1;16632 -1;17408 -1;18775 -2;19829 -2;23102 -1;23437 -1;22381 -1;24422 -1;26358 -2;27220 -2;30\
    690 -1;31220 -1;25243 -1;25503 -1;28809 -2;29529 -2;31572 -1;31964 -1;32400 -1;32934 -1;33632 \
    -2;34157 -2;34451 -1;34584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06759 B07680.17;16632 B07680.18;17408 B07680.19;18775 B07680.20;19829 B07680.21;18775 B07680.2\
    2;19829 B07680.23;23102 B07680.24;23437 B07680.25;22381 B07680.26;24422 B07680.103;26358 B0768\
    0.28;27220 B07680.29;26358 B07680.30;27220 B07680.99;30690 B07680.32;31220 B07680.33;25243 B07\
    680.34;25503 B07680.35;28809 B07680.36;29529 B07680.37;28809 B07680.38;29529 B07680.39;31572 B\
    07680.40;31964 B07680.41;32400 B07680.42;32934 B07680.43;33632 B07680.44;34157 B07680.45;3363\
    2 B07680.46;34157 B07680.47;34451 B07680.48;34584 B07680.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06754 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1005609) 33554432, degreeTerms% "06754 1;0\
    6758 -1;17248 -1;17408 -1;19636 -2;19829 -2;23349 -1;23437 -1;24343 -1;24422 -1;27085 -2;2\
    7220 -2;31168 -1;31220 -1;25441 -1;25503 -1;29373 -2;29529 -2;31910 -1;31964 -1;32876 -1;3\
    2934 -1;34066 -2;34157 -2;34512 -1;34584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06758 B07680.17;17248 B07680.117;17408 B07680.19;19636 B07680.51;19829 B07680.21;19636 B07680.\
    52;19829 B07680.23;23349 B07680.53;23437 B07680.25;24343 B07680.54;24422 B07680.103;27085 B076\
    80.55;27220 B07680.29;27085 B07680.56;27220 B07680.99;31168 B07680.57;31220 B07680.33;25441 B0\
    7680.58;25503 B07680.35;29373 B07680.59;29529 B07680.37;29373 B07680.60;29529 B07680.39;31910 \
    B07680.61;31964 B07680.41;32876 B07680.62;32934 B07680.43;34066 B07680.63;34157 B07680.45;3406\
    6 B07680.64;34157 B07680.47;34512 B07680.65;34584 B07680.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06754 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2311269) 67108864, degreeTerms% "06754 1;0\
    6757 -1;18496 -1;18775 -1;19636 -1;19829 -1;22827 -1;23102 -1;23349 -1;23437 -1;26137 -1;2\
    6358 -1;27085 -1;27220 -1;30646 -1;30690 -1;31168 -1;31220 -1;28677 -1;28809 -1;29373 -1;2\
    9529 -1;31526 -1;31572 -1;31910 -1;31964 -1;33554 -1;33632 -1;34066 -1;34157 -1;34413 -1;3\
    4451 -1;34512 -1;34584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06757 B07680.100;18496 B07680.66;18775 B07680.20;19636 B07680.51;19829 B07680.21;22827 B07680.\
    67;23102 B07680.24;23349 B07680.53;23437 B07680.25;26137 B07680.68;26358 B07680.28;27085 B0768\
    0.55;27220 B07680.29;30646 B07680.69;30690 B07680.32;31168 B07680.57;31220 B07680.33;28677 B07\
    680.70;28809 B07680.36;29373 B07680.59;29529 B07680.37;31526 B07680.71;31572 B07680.40;31910 B\
    07680.61;31964 B07680.41;33554 B07680.72;33632 B07680.44;34066 B07680.63;34157 B07680.45;3441\
    3 B07680.73;34451 B07680.48;34512 B07680.65;34584 B07680.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07824


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06754 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2311269) 67108864, degreeTerms% "06754 1;06\
    757 -1;18496 -1;18775 -1;19636 -1;19829 -1;22827 -1;23102 -1;23349 -1;23437 -1;26137 -1;26\
    358 -1;27085 -1;27220 -1;30646 -1;30690 -1;31168 -1;31220 -1;28677 -1;28809 -1;29373 -1;29\
    529 -1;31526 -1;31572 -1;31910 -1;31964 -1;33554 -1;33632 -1;34066 -1;34157 -1;34413 -1;34\
    451 -1;34512 -1;34584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06757 B07680.100;18496 B07680.66;18775 B07680.20;19636 B07680.51;19829 B07680.21;22827 B07680.\
    67;23102 B07680.24;23349 B07680.53;23437 B07680.25;26137 B07680.68;26358 B07680.28;27085 B0768\
    0.55;27220 B07680.29;30646 B07680.69;30690 B07680.32;31168 B07680.57;31220 B07680.33;28677 B07\
    680.70;28809 B07680.36;29373 B07680.59;29529 B07680.37;31526 B07680.71;31572 B07680.40;31910 B\
    07680.61;31964 B07680.41;33554 B07680.72;33632 B07680.44;34066 B07680.63;34157 B07680.45;3441\
    3 B07680.73;34451 B07680.48;34512 B07680.65;34584 B07680.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06754 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-53587) 33554432, degreeTerms% "06754 1;0675\
    6 -1;21943 -1;22381 -1;24343 -1;24422 -1;26137 -2;26358 -2;27085 -2;27220 -2;30646 -1;3069\
    0 -1;31168 -1;31220 -1;32352 -1;32400 -1;32876 -1;32934 -1;33554 -2;33632 -2;34066 -2;3415\
    7 -2;34413 -1;34451 -1;34512 -1;34584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06756 B07680.17;21943 B07680.78;22381 B07680.26;24343 B07680.54;24422 B07680.103;26137 B07680.\
    68;26358 B07680.28;27085 B07680.55;27220 B07680.29;26137 B07680.75;26358 B07680.30;27085 B0768\
    0.56;27220 B07680.99;30646 B07680.69;30690 B07680.32;31168 B07680.57;31220 B07680.33;32352 B07\
    680.79;32400 B07680.42;32876 B07680.62;32934 B07680.43;33554 B07680.72;33632 B07680.44;34066 B\
    07680.63;34157 B07680.45;33554 B07680.77;33632 B07680.46;34066 B07680.64;34157 B07680.47;3441\
    3 B07680.73;34451 B07680.48;34512 B07680.65;34584 B07680.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06754 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2397727) 67108864, degreeTerms% "06754 1;06755 \
    -1;25059 -1;25243 -1;25441 -1;25503 -1;28677 -2;28809 -2;29373 -2;29529 -2;31526 -1;31572 -1;3\
    1910 -1;31964 -1;32352 -1;32400 -1;32876 -1;32934 -1;33554 -2;33632 -2;34066 -2;34157 -2;3441\
    3 -1;34451 -1;34512 -1;34584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06755 B07680.17;25059 B07680.80;25243 B07680.34;25441 B07680.58;25503 B07680.35;28677 B07680.7\
    0;28809 B07680.36;29373 B07680.59;29529 B07680.37;28677 B07680.76;28809 B07680.38;29373 B07680\
    .60;29529 B07680.39;31526 B07680.71;31572 B07680.40;31910 B07680.61;31964 B07680.41;32352 B076\
    80.79;32400 B07680.42;32876 B07680.62;32934 B07680.43;33554 B07680.72;33632 B07680.44;34066 B0\
    7680.63;34157 B07680.45;33554 B07680.77;33632 B07680.46;34066 B07680.64;34157 B07680.47;34413 \
    B07680.73;34451 B07680.48;34512 B07680.65;34584 B07680.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06760 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-609093) 67108864, degreeTerms% "06760 1;06765 -\
    1;16633 -1;17409 -1;18772 -2;19830 -2;23103 -1;23438 -1;22384 -1;24423 -1;26357 -2;27222 -2;30\
    691 -1;31221 -1;25245 -1;25505 -1;28812 -2;29532 -2;31573 -1;31965 -1;32401 -1;32935 -1;33633 \
    -2;34158 -2;34452 -1;34585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06765 B07680.17;16633 B07680.18;17409 B07680.19;18772 B07680.20;19830 B07680.21;18772 B07680.2\
    2;19830 B07680.23;23103 B07680.24;23438 B07680.25;22384 B07680.26;24423 B07680.27;26357 B07680\
    .28;27222 B07680.29;26357 B07680.30;27222 B07680.99;30691 B07680.32;31221 B07680.33;25245 B076\
    80.34;25505 B07680.35;28812 B07680.36;29532 B07680.37;28812 B07680.38;29532 B07680.39;31573 B0\
    7680.40;31965 B07680.41;32401 B07680.42;32935 B07680.43;33633 B07680.44;34158 B07680.45;33633 \
    B07680.46;34158 B07680.47;34452 B07680.48;34585 B07680.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06760 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (14691) 4194304, degreeTerms% "06760 1;06764 \
    -1;17252 -1;17409 -1;19637 -2;19830 -2;23350 -1;23438 -1;24347 -1;24423 -1;27088 -2;27222 \
    -2;31169 -1;31221 -1;25443 -1;25505 -1;29376 -2;29532 -2;31913 -1;31965 -1;32877 -1;32935 \
    -1;34067 -2;34158 -2;34513 -1;34585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06764 B07680.17;17252 B07680.50;17409 B07680.19;19637 B07680.51;19830 B07680.21;19637 B07680.5\
    2;19830 B07680.23;23350 B07680.53;23438 B07680.25;24347 B07680.54;24423 B07680.27;27088 B07680\
    .55;27222 B07680.29;27088 B07680.56;27222 B07680.99;31169 B07680.57;31221 B07680.33;25443 B076\
    80.58;25505 B07680.35;29376 B07680.59;29532 B07680.37;29376 B07680.60;29532 B07680.39;31913 B0\
    7680.61;31965 B07680.41;32877 B07680.62;32935 B07680.43;34067 B07680.63;34158 B07680.45;34067 \
    B07680.64;34158 B07680.47;34513 B07680.65;34585 B07680.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06760 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (109045) 67108864, degreeTerms% "06760 1;0676\
    3 -1;18493 -1;18772 -1;19637 -1;19830 -1;22828 -1;23103 -1;23350 -1;23438 -1;26136 -1;2635\
    7 -1;27088 -1;27222 -1;30647 -1;30691 -1;31169 -1;31221 -1;28680 -1;28812 -1;29376 -1;2953\
    2 -1;31529 -1;31573 -1;31913 -1;31965 -1;33555 -1;33633 -1;34067 -1;34158 -1;34414 -1;3445\
    2 -1;34513 -1;34585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06763 B07680.100;18493 B07680.66;18772 B07680.20;19637 B07680.51;19830 B07680.21;22828 B07680.\
    67;23103 B07680.24;23350 B07680.53;23438 B07680.25;26136 B07680.68;26357 B07680.28;27088 B0768\
    0.55;27222 B07680.29;30647 B07680.69;30691 B07680.32;31169 B07680.57;31221 B07680.33;28680 B07\
    680.70;28812 B07680.36;29376 B07680.59;29532 B07680.37;31529 B07680.71;31573 B07680.40;31913 B\
    07680.61;31965 B07680.41;33555 B07680.72;33633 B07680.44;34067 B07680.63;34158 B07680.45;3441\
    4 B07680.73;34452 B07680.48;34513 B07680.65;34585 B07680.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (109045) 67108864, degreeTerms% "06760 1;0676\
    3 -1;18493 -1;18772 -1;19637 -1;19830 -1;22828 -1;23103 -1;23350 -1;23438 -1;26136 -1;2635\
    7 -1;27088 -1;27222 -1;30647 -1;30691 -1;31169 -1;31221 -1;28680 -1;28812 -1;29376 -1;2953\
    2 -1;31529 -1;31573 -1;31913 -1;31965 -1;33555 -1;33633 -1;34067 -1;34158 -1;34414 -1;3445\
    2 -1;34513 -1;34585 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06760 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1863109) 67108864, degreeTerms% "06760 1;06762 -\
    1;21946 -1;22384 -1;24347 -1;24423 -1;26136 -2;26357 -2;27088 -2;27222 -2;30647 -1;30691 -1;31\
    169 -1;31221 -1;32353 -1;32401 -1;32877 -1;32935 -1;33555 -2;33633 -2;34067 -2;34158 -2;34414 \
    -1;34452 -1;34513 -1;34585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06762 B07680.17;21946 B07680.78;22384 B07680.26;24347 B07680.54;24423 B07680.27;26136 B07680.6\
    8;26357 B07680.28;27088 B07680.55;27222 B07680.29;26136 B07680.75;26357 B07680.30;27088 B07680\
    .56;27222 B07680.99;30647 B07680.69;30691 B07680.32;31169 B07680.57;31221 B07680.33;32353 B076\
    80.79;32401 B07680.42;32877 B07680.62;32935 B07680.43;33555 B07680.72;33633 B07680.44;34067 B0\
    7680.63;34158 B07680.45;33555 B07680.77;33633 B07680.46;34067 B07680.64;34158 B07680.47;34414 \
    B07680.73;34452 B07680.48;34513 B07680.65;34585 B07680.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06760 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-62655) 33554432, degreeTerms% "06760 1;0676\
    1 -1;25061 -1;25245 -1;25443 -1;25505 -1;28680 -2;28812 -2;29376 -2;29532 -2;31529 -1;3157\
    3 -1;31913 -1;31965 -1;32353 -1;32401 -1;32877 -1;32935 -1;33555 -2;33633 -2;34067 -2;3415\
    8 -2;34414 -1;34452 -1;34513 -1;34585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06761 B07680.17;25061 B07680.80;25245 B07680.34;25443 B07680.58;25505 B07680.35;28680 B07680.7\
    0;28812 B07680.36;29376 B07680.59;29532 B07680.37;28680 B07680.76;28812 B07680.38;29376 B07680\
    .60;29532 B07680.39;31529 B07680.71;31573 B07680.40;31913 B07680.61;31965 B07680.41;32353 B076\
    80.79;32401 B07680.42;32877 B07680.62;32935 B07680.43;33555 B07680.72;33633 B07680.44;34067 B0\
    7680.63;34158 B07680.45;33555 B07680.77;33633 B07680.46;34067 B07680.64;34158 B07680.47;34414 \
    B07680.73;34452 B07680.48;34513 B07680.65;34585 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03099 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-374397) 33554432, degreeTerms% "03099 1;03103 -\
    1;06772 -1;08071 -1;10627 -1;11485 -1;10711 -1;11530 -1;13971 -1;14331 -1;13010 -1;14495 -1;14\
    725 -1;15131 -1;14875 -1;15202 -1;15487 -1;15636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03103 B07680.0;06772 B07680.91;08071 B07680.81;10627 B07680.92;11485 B07680.83;10711 B076\
      80.93;11530 B07680.85;13971 B07680.94;14331 B07680.87;13010 B07680.3;14495 B07680.4;1472\
      5 B07680.7;15131 B07680.8;14875 B07680.11;15202 B07680.12;15487 B07680.121;15636 B07680.\
      16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03099 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (2673) 8388608, degreeTerms% "03099 1;03108 -1;0\
    6660 -1;08071 -1;10415 -1;11485 -1;10478 -1;11530 -1;13831 -1;14331 -1;12878 -1;14495 -1;1468\
    6 -1;15131 -1;14830 -1;15202 -1;15455 -1;15636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03108 B07680.0;06660 B07680.17;08071 B07680.81;10415 B07680.82;11485 B07680.83;10478 B076\
      80.84;11530 B07680.85;13831 B07680.86;14331 B07680.87;12878 B07680.2;14495 B07680.4;1468\
      6 B07680.6;15131 B07680.8;14830 B07680.10;15202 B07680.12;15455 B07680.14;15636 B07680.1\
      6"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03099 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-137965) 8388608, degreeTerms% "03099 1;03102 -\
    1;08341 -1;10627 -1;10415 -1;11485 -1;10997 -1;13971 -1;13831 -1;14331 -1;11117 -1;14725 -1;14\
    686 -1;15131 -1;11788 -1;15487 -1;15455 -1;15636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03102 B07680.0;08341 B07680.97;10415 B07680.82;10627 B07680.92;11485 B07680.83;10997 B076\
      80.98;13831 B07680.86;13971 B07680.94;14331 B07680.87;11117 B07680.5;14686 B07680.6;1472\
      5 B07680.7;15131 B07680.8;11788 B07680.122;15455 B07680.14;15487 B07680.121;15636 B07680\
      .16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03099 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-158009) 67108864, degreeTerms% "03099 1;03101 \
    -1;08442 -1;10711 -1;10478 -1;11530 -1;10997 -1;13971 -1;13831 -1;14331 -1;11245 -1;14875 -1;1\
    4830 -1;15202 -1;11788 -1;15487 -1;15455 -1;15636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03101 B07680.0;08442 B07680.102;10478 B07680.84;10711 B07680.93;11530 B07680.85;10997 B07680.9\
    8;13831 B07680.86;13971 B07680.94;14331 B07680.87;11245 B07680.9;14830 B07680.10;14875 B07680.\
    11;15202 B07680.12;11788 B07680.122;15455 B07680.14;15487 B07680.121;15636 B07680.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03099 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1564101) 67108864, degreeTerms% "03099 1;0\
    3100 -1;09156 -1;13010 -1;12878 -1;14495 -1;11117 -1;14725 -1;14686 -1;15131 -1;11245 -1;1\
    4875 -1;14830 -1;15202 -1;11788 -1;15487 -1;15455 -1;15636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03100 B07680.0;09156 B07680.1;12878 B07680.2;13010 B07680.3;14495 B07680.4;11117 B07680.5;1468\
    6 B07680.6;14725 B07680.7;15131 B07680.8;11245 B07680.9;14830 B07680.10;14875 B07680.11;15202 \
    B07680.12;11788 B07680.122;15455 B07680.14;15487 B07680.121;15636 B07680.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06766 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1799487) 67108864, degreeTerms% "06766 1;0\
    6772 -1;16634 -1;17410 -1;18776 -1;19831 -1;18788 -1;19835 -1;23105 -1;23439 -1;22392 -1;2\
    4424 -1;26361 -1;27223 -1;26379 -1;27230 -1;30703 -1;31239 -1;25259 -1;25517 -1;28820 -1;2\
    9548 -1;28826 -1;29554 -1;31585 -1;31983 -1;32411 -1;32951 -1;33652 -1;34185 -1;33656 -1;3\
    4189 -1;34453 -1;34586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06772 B07680.17;16634 B07680.18;17410 B07680.19;18776 B07680.20;19831 B07680.21;18788 B07680.2\
    2;19835 B07680.23;23105 B07680.24;23439 B07680.25;22392 B07680.26;24424 B07680.27;26361 B07680\
    .28;27223 B07680.29;26379 B07680.30;27230 B07680.31;30703 B07680.32;31239 B07680.33;25259 B076\
    80.34;25517 B07680.35;28820 B07680.36;29548 B07680.37;28826 B07680.38;29554 B07680.39;31585 B0\
    7680.40;31983 B07680.41;32411 B07680.42;32951 B07680.43;33652 B07680.44;34185 B07680.45;33656 \
    B07680.46;34189 B07680.47;34453 B07680.48;34586 B07680.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06766 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1225939) 33554432, degreeTerms% "06766 1;0\
    6771 -1;17236 -1;17410 -1;19639 -1;19831 -1;19645 -1;19835 -1;23352 -1;23439 -1;24353 -1;2\
    4424 -1;27090 -1;27223 -1;27108 -1;27230 -1;31174 -1;31239 -1;25428 -1;25517 -1;29392 -1;2\
    9548 -1;29398 -1;29554 -1;31918 -1;31983 -1;32893 -1;32951 -1;34094 -1;34185 -1;34098 -1;3\
    4189 -1;34514 -1;34586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06771 B07680.17;17236 B07680.117;17410 B07680.19;19639 B07680.51;19831 B07680.21;19645 B07680.\
    52;19835 B07680.23;23352 B07680.53;23439 B07680.25;24353 B07680.54;24424 B07680.27;27090 B0768\
    0.55;27223 B07680.29;27108 B07680.56;27230 B07680.31;31174 B07680.57;31239 B07680.33;25428 B07\
    680.118;25517 B07680.35;29392 B07680.59;29548 B07680.37;29398 B07680.60;29554 B07680.39;31918 \
    B07680.61;31983 B07680.41;32893 B07680.62;32951 B07680.43;34094 B07680.63;34185 B07680.45;3409\
    8 B07680.64;34189 B07680.47;34514 B07680.65;34586 B07680.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07840


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06766 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1049671) 67108864, degreeTerms% "06766 1;06\
    770 -1;18497 -1;18776 -1;19639 -1;19831 -1;22830 -1;23105 -1;23352 -1;23439 -1;26140 -1;26\
    361 -1;27090 -1;27223 -1;30648 -1;30703 -1;31174 -1;31239 -1;28688 -1;28820 -1;29392 -1;29\
    548 -1;31530 -1;31585 -1;31918 -1;31983 -1;33574 -1;33652 -1;34094 -1;34185 -1;34415 -1;34\
    453 -1;34514 -1;34586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06770 B07680.17;18497 B07680.66;18776 B07680.20;19639 B07680.51;19831 B07680.21;22830 B07680.6\
    7;23105 B07680.24;23352 B07680.53;23439 B07680.25;26140 B07680.68;26361 B07680.28;27090 B07680\
    .55;27223 B07680.29;30648 B07680.69;30703 B07680.32;31174 B07680.57;31239 B07680.33;28688 B076\
    80.70;28820 B07680.36;29392 B07680.59;29548 B07680.37;31530 B07680.71;31585 B07680.40;31918 B0\
    7680.61;31983 B07680.41;33574 B07680.72;33652 B07680.44;34094 B07680.63;34185 B07680.45;34415 \
    B07680.73;34453 B07680.48;34514 B07680.65;34586 B07680.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06766 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1098543) 67108864, degreeTerms% "06766 1;06\
    769 -1;18509 -1;18788 -1;19645 -1;19835 -1;22830 -1;23105 -1;23352 -1;23439 -1;26158 -1;26\
    379 -1;27108 -1;27230 -1;30648 -1;30703 -1;31174 -1;31239 -1;28694 -1;28826 -1;29398 -1;29\
    554 -1;31530 -1;31585 -1;31918 -1;31983 -1;33578 -1;33656 -1;34098 -1;34189 -1;34415 -1;34\
    453 -1;34514 -1;34586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06769 B07680.17;18509 B07680.74;18788 B07680.22;19645 B07680.52;19835 B07680.23;22830 B07680.6\
    7;23105 B07680.24;23352 B07680.53;23439 B07680.25;26158 B07680.75;26379 B07680.30;27108 B07680\
    .56;27230 B07680.31;30648 B07680.69;30703 B07680.32;31174 B07680.57;31239 B07680.33;28694 B076\
    80.76;28826 B07680.38;29398 B07680.60;29554 B07680.39;31530 B07680.71;31585 B07680.40;31918 B0\
    7680.61;31983 B07680.41;33578 B07680.77;33656 B07680.46;34098 B07680.64;34189 B07680.47;34415 \
    B07680.73;34453 B07680.48;34514 B07680.65;34586 B07680.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06766 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (34691) 8388608, degreeTerms% "06766 1;06768 \
    -1;21954 -1;22392 -1;24353 -1;24424 -1;26140 -1;26361 -1;27090 -1;27223 -1;26158 -1;26379 \
    -1;27108 -1;27230 -1;30648 -1;30703 -1;31174 -1;31239 -1;32363 -1;32411 -1;32893 -1;32951 \
    -1;33574 -1;33652 -1;34094 -1;34185 -1;33578 -1;33656 -1;34098 -1;34189 -1;34415 -1;34453 \
    -1;34514 -1;34586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06768 B07680.17;21954 B07680.78;22392 B07680.26;24353 B07680.54;24424 B07680.27;26140 B07680.6\
    8;26361 B07680.28;27090 B07680.55;27223 B07680.29;26158 B07680.75;26379 B07680.30;27108 B07680\
    .56;27230 B07680.31;30648 B07680.69;30703 B07680.32;31174 B07680.57;31239 B07680.33;32363 B076\
    80.79;32411 B07680.42;32893 B07680.62;32951 B07680.43;33574 B07680.72;33652 B07680.44;34094 B0\
    7680.63;34185 B07680.45;33578 B07680.77;33656 B07680.46;34098 B07680.64;34189 B07680.47;34415 \
    B07680.73;34453 B07680.48;34514 B07680.65;34586 B07680.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06766 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2591) 33554432, degreeTerms% "06766 1;0676\
    7 -1;25075 -1;25259 -1;25428 -1;25517 -1;28688 -1;28820 -1;29392 -1;29548 -1;28694 -1;2882\
    6 -1;29398 -1;29554 -1;31530 -1;31585 -1;31918 -1;31983 -1;32363 -1;32411 -1;32893 -1;3295\
    1 -1;33574 -1;33652 -1;34094 -1;34185 -1;33578 -1;33656 -1;34098 -1;34189 -1;34415 -1;3445\
    3 -1;34514 -1;34586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06767 B07680.17;25075 B07680.80;25259 B07680.34;25428 B07680.118;25517 B07680.35;28688 B07680.\
    70;28820 B07680.36;29392 B07680.59;29548 B07680.37;28694 B07680.76;28826 B07680.38;29398 B0768\
    0.60;29554 B07680.39;31530 B07680.71;31585 B07680.40;31918 B07680.61;31983 B07680.41;32363 B07\
    680.79;32411 B07680.42;32893 B07680.62;32951 B07680.43;33574 B07680.72;33652 B07680.44;34094 B\
    07680.63;34185 B07680.45;33578 B07680.77;33656 B07680.46;34098 B07680.64;34189 B07680.47;3441\
    5 B07680.73;34453 B07680.48;34514 B07680.65;34586 B07680.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03117 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1515149) 67108864, degreeTerms% "03117 1;03120 \
    -1;06778 -1;08076 -1;10648 -2;11492 -2;13977 -1;14337 -1;13016 -1;14505 -1;14778 -2;15150 -2;1\
    5493 -1;15642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03120 B07680.0;06778 B07680.91;08076 B07680.81;10648 B07680.92;11492 B07680.83;10648 B076\
      80.93;11492 B07680.85;13977 B07680.94;14337 B07680.87;13016 B07680.3;14505 B07680.4;1477\
      8 B07680.7;15150 B07680.8;14778 B07680.95;15150 B07680.89;15493 B07680.121;15642 B07680.\
      16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03117 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2200375) 67108864, degreeTerms% "03117 1;03124 \
    -1;06666 -1;08076 -1;10422 -2;11492 -2;13837 -1;14337 -1;12884 -1;14505 -1;14706 -2;15150 -2;1\
    5461 -1;15642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03124 B07680.0;06666 B07680.17;08076 B07680.81;10422 B07680.82;11492 B07680.83;10422 B076\
      80.84;11492 B07680.85;13837 B07680.86;14337 B07680.87;12884 B07680.2;14505 B07680.4;1470\
      6 B07680.88;15150 B07680.8;14706 B07680.10;15150 B07680.89;15461 B07680.90;15642 B07680.\
      16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03117 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1020897) 67108864, degreeTerms% "03117 1;03119 \
    -1;08368 -1;10648 -1;10422 -1;11492 -1;11017 -1;13977 -1;13837 -1;14337 -1;11158 -1;14778 -1;1\
    4706 -1;15150 -1;11800 -1;15493 -1;15461 -1;15642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03119 B07680.96;08368 B07680.97;10422 B07680.82;10648 B07680.92;11492 B07680.83;11017 B07680.9\
    8;13837 B07680.86;13977 B07680.94;14337 B07680.87;11158 B07680.5;14706 B07680.88;14778 B07680.\
    7;15150 B07680.8;11800 B07680.122;15461 B07680.90;15493 B07680.121;15642 B07680.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1020897) 67108864, degreeTerms% "03117 1;03119 \
    -1;08368 -1;10648 -1;10422 -1;11492 -1;11017 -1;13977 -1;13837 -1;14337 -1;11158 -1;14778 -1;1\
    4706 -1;15150 -1;11800 -1;15493 -1;15461 -1;15642 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03117 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-74707) 4194304, degreeTerms% "03117 1;03118 -1;\
    09169 -1;13016 -1;12884 -1;14505 -1;11158 -2;14778 -2;14706 -2;15150 -2;11800 -1;15493 -1;1546\
    1 -1;15642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03118 B07680.0;09169 B07680.1;12884 B07680.2;13016 B07680.3;14505 B07680.4;11158 B07680.5;1470\
    6 B07680.88;14778 B07680.7;15150 B07680.8;11158 B07680.9;14706 B07680.10;14778 B07680.95;1515\
    0 B07680.89;11800 B07680.122;15461 B07680.90;15493 B07680.121;15642 B07680.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06773 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4704285) 67108864, degreeTerms% "06773 1;06778 \
    -1;16635 -1;17411 -1;18779 -2;19832 -2;23106 -1;23440 -1;22393 -1;24426 -1;26365 -2;27226 -2;3\
    0704 -1;31240 -1;25260 -1;25518 -1;28821 -2;29549 -2;31586 -1;31984 -1;32412 -1;32952 -1;3365\
    3 -2;34186 -2;34454 -1;34587 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06778 B07680.17;16635 B07680.18;17411 B07680.19;18779 B07680.20;19832 B07680.21;18779 B07680.2\
    2;19832 B07680.23;23106 B07680.24;23440 B07680.25;22393 B07680.26;24426 B07680.27;26365 B07680\
    .28;27226 B07680.29;26365 B07680.30;27226 B07680.99;30704 B07680.32;31240 B07680.33;25260 B076\
    80.34;25518 B07680.35;28821 B07680.36;29549 B07680.37;28821 B07680.38;29549 B07680.39;31586 B0\
    7680.40;31984 B07680.41;32412 B07680.42;32952 B07680.43;33653 B07680.44;34186 B07680.45;33653 \
    B07680.46;34186 B07680.47;34454 B07680.48;34587 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06773 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4433741) 67108864, degreeTerms% "06773 1;0\
    6777 -1;17237 -1;17411 -1;19640 -2;19832 -2;23353 -1;23440 -1;24354 -1;24426 -1;27093 -2;2\
    7226 -2;31175 -1;31240 -1;25429 -1;25518 -1;29393 -2;29549 -2;31919 -1;31984 -1;32894 -1;3\
    2952 -1;34095 -2;34186 -2;34515 -1;34587 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06777 B07680.17;17237 B07680.117;17411 B07680.19;19640 B07680.51;19832 B07680.21;19640 B07680.\
    52;19832 B07680.23;23353 B07680.53;23440 B07680.25;24354 B07680.54;24426 B07680.27;27093 B0768\
    0.55;27226 B07680.29;27093 B07680.56;27226 B07680.99;31175 B07680.57;31240 B07680.33;25429 B07\
    680.118;25518 B07680.35;29393 B07680.59;29549 B07680.37;29393 B07680.60;29549 B07680.39;31919 \
    B07680.61;31984 B07680.41;32894 B07680.62;32952 B07680.43;34095 B07680.63;34186 B07680.45;3409\
    5 B07680.64;34186 B07680.47;34515 B07680.65;34587 B07680.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06773 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (897643) 33554432, degreeTerms% "06773 1;06776 -\
    1;18500 -1;18779 -1;19640 -1;19832 -1;22831 -1;23106 -1;23353 -1;23440 -1;26144 -1;26365 -1;27\
    093 -1;27226 -1;30649 -1;30704 -1;31175 -1;31240 -1;28689 -1;28821 -1;29393 -1;29549 -1;31531 \
    -1;31586 -1;31919 -1;31984 -1;33575 -1;33653 -1;34095 -1;34186 -1;34416 -1;34454 -1;34515 -1;3\
    4587 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06776 B07680.100;18500 B07680.66;18779 B07680.20;19640 B07680.51;19832 B07680.21;22831 B07680.\
    67;23106 B07680.24;23353 B07680.53;23440 B07680.25;26144 B07680.68;26365 B07680.28;27093 B0768\
    0.55;27226 B07680.29;30649 B07680.69;30704 B07680.32;31175 B07680.57;31240 B07680.33;28689 B07\
    680.70;28821 B07680.36;29393 B07680.59;29549 B07680.37;31531 B07680.71;31586 B07680.40;31919 B\
    07680.61;31984 B07680.41;33575 B07680.72;33653 B07680.44;34095 B07680.63;34186 B07680.45;3441\
    6 B07680.73;34454 B07680.48;34515 B07680.65;34587 B07680.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (897643) 33554432, degreeTerms% "06773 1;06776 -\
    1;18500 -1;18779 -1;19640 -1;19832 -1;22831 -1;23106 -1;23353 -1;23440 -1;26144 -1;26365 -1;27\
    093 -1;27226 -1;30649 -1;30704 -1;31175 -1;31240 -1;28689 -1;28821 -1;29393 -1;29549 -1;31531 \
    -1;31586 -1;31919 -1;31984 -1;33575 -1;33653 -1;34095 -1;34186 -1;34416 -1;34454 -1;34515 -1;3\
    4587 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06773 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-7501095) 33554432, degreeTerms% "06773 1;0\
    6775 -1;21955 -1;22393 -1;24354 -1;24426 -1;26144 -2;26365 -2;27093 -2;27226 -2;30649 -1;3\
    0704 -1;31175 -1;31240 -1;32364 -1;32412 -1;32894 -1;32952 -1;33575 -2;33653 -2;34095 -2;3\
    4186 -2;34416 -1;34454 -1;34515 -1;34587 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06775 B07680.17;21955 B07680.78;22393 B07680.26;24354 B07680.54;24426 B07680.27;26144 B07680.6\
    8;26365 B07680.28;27093 B07680.55;27226 B07680.29;26144 B07680.75;26365 B07680.30;27093 B07680\
    .56;27226 B07680.99;30649 B07680.69;30704 B07680.32;31175 B07680.57;31240 B07680.33;32364 B076\
    80.79;32412 B07680.42;32894 B07680.62;32952 B07680.43;33575 B07680.72;33653 B07680.44;34095 B0\
    7680.63;34186 B07680.45;33575 B07680.77;33653 B07680.46;34095 B07680.64;34186 B07680.47;34416 \
    B07680.73;34454 B07680.48;34515 B07680.65;34587 B07680.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06773 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-965969) 67108864, degreeTerms% "06773 1;06774 \
    -1;25076 -1;25260 -1;25429 -1;25518 -1;28689 -2;28821 -2;29393 -2;29549 -2;31531 -1;31586 -1;3\
    1919 -1;31984 -1;32364 -1;32412 -1;32894 -1;32952 -1;33575 -2;33653 -2;34095 -2;34186 -2;3441\
    6 -1;34454 -1;34515 -1;34587 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06774 B07680.17;25076 B07680.80;25260 B07680.34;25429 B07680.118;25518 B07680.35;28689 B07680.\
    70;28821 B07680.36;29393 B07680.59;29549 B07680.37;28689 B07680.76;28821 B07680.38;29393 B0768\
    0.60;29549 B07680.39;31531 B07680.71;31586 B07680.40;31919 B07680.61;31984 B07680.41;32364 B07\
    680.79;32412 B07680.42;32894 B07680.62;32952 B07680.43;33575 B07680.72;33653 B07680.44;34095 B\
    07680.63;34186 B07680.45;33575 B07680.77;33653 B07680.46;34095 B07680.64;34186 B07680.47;3441\
    6 B07680.73;34454 B07680.48;34515 B07680.65;34587 B07680.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03136 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-964911) 67108864, degreeTerms% "03136 1;03140 \
    -1;06785 -1;08083 -1;10655 -1;11498 -1;10718 -1;11543 -1;13984 -1;14343 -1;12978 -1;14500 -1;1\
    4764 -1;15143 -1;14868 -1;15207 -1;15502 -1;15649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03140 B07680.0;06785 B07680.91;08083 B07680.81;10655 B07680.92;11498 B07680.83;10718 B076\
      80.93;11543 B07680.85;13984 B07680.94;14343 B07680.87;12978 B07680.3;14500 B07680.101;14\
      764 B07680.7;15143 B07680.8;14868 B07680.11;15207 B07680.89;15502 B07680.121;15649 B0768\
      0.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07840
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07856


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03136 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3031835) 67108864, degreeTerms% "03136 1;03145 \
    -1;06673 -1;08083 -1;10429 -1;11498 -1;10485 -1;11543 -1;13851 -1;14343 -1;12840 -1;14500 -1;1\
    4692 -1;15143 -1;14738 -1;15207 -1;15468 -1;15649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03145 B07680.0;06673 B07680.17;08083 B07680.81;10429 B07680.82;11498 B07680.83;10485 B076\
      80.84;11543 B07680.85;13851 B07680.86;14343 B07680.87;12840 B07680.2;14500 B07680.101;14\
      692 B07680.88;15143 B07680.8;14738 B07680.10;15207 B07680.89;15468 B07680.90;15649 B0768\
      0.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03136 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2076011) 67108864, degreeTerms% "03136 1;03139 \
    -1;08375 -1;10655 -1;10429 -1;11498 -1;11035 -1;13984 -1;13851 -1;14343 -1;11137 -1;14764 -1;1\
    4692 -1;15143 -1;11810 -1;15502 -1;15468 -1;15649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03139 B07680.0;08375 B07680.97;10429 B07680.82;10655 B07680.92;11498 B07680.83;11035 B076\
      80.98;13851 B07680.86;13984 B07680.94;14343 B07680.87;11137 B07680.5;14692 B07680.88;147\
      64 B07680.7;15143 B07680.8;11810 B07680.122;15468 B07680.90;15502 B07680.121;15649 B0768\
      0.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03136 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-262061) 8388608, degreeTerms% "03136 1;0313\
    8 -1;08449 -1;10718 -1;10485 -1;11543 -1;11035 -1;13984 -1;13851 -1;14343 -1;11218 -1;1486\
    8 -1;14738 -1;15207 -1;11810 -1;15502 -1;15468 -1;15649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03138 B07680.0;08449 B07680.102;10485 B07680.84;10718 B07680.93;11543 B07680.85;11035 B07680.9\
    8;13851 B07680.86;13984 B07680.94;14343 B07680.87;11218 B07680.9;14738 B07680.10;14868 B07680.\
    11;15207 B07680.89;11810 B07680.122;15468 B07680.90;15502 B07680.121;15649 B07680.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03136 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1110761) 33554432, degreeTerms% "03136 1;03137 \
    -1;09113 -1;12978 -1;12840 -1;14500 -1;11137 -1;14764 -1;14692 -1;15143 -1;11218 -1;14868 -1;1\
    4738 -1;15207 -1;11810 -1;15502 -1;15468 -1;15649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03137 B07680.0;09113 B07680.1;12840 B07680.2;12978 B07680.3;14500 B07680.101;11137 B07680.5;14\
    692 B07680.88;14764 B07680.7;15143 B07680.8;11218 B07680.9;14738 B07680.10;14868 B07680.11;152\
    07 B07680.89;11810 B07680.122;15468 B07680.90;15502 B07680.121;15649 B07680.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06779 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2763927) 33554432, degreeTerms% "06779 1;06\
    785 -1;16636 -1;17412 -1;18780 -1;19833 -1;18789 -1;19837 -1;23107 -1;23441 -1;22387 -1;24\
    425 -1;26364 -1;27225 -1;26377 -1;27231 -1;30705 -1;31241 -1;25261 -1;25519 -1;28822 -1;29\
    550 -1;28827 -1;29555 -1;31587 -1;31985 -1;32413 -1;32953 -1;33654 -1;34187 -1;33657 -1;34\
    190 -1;34455 -1;34588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06785 B07680.17;16636 B07680.18;17412 B07680.19;18780 B07680.20;19833 B07680.21;18789 B07680.2\
    2;19837 B07680.23;23107 B07680.24;23441 B07680.25;22387 B07680.26;24425 B07680.103;26364 B0768\
    0.28;27225 B07680.29;26377 B07680.30;27231 B07680.99;30705 B07680.32;31241 B07680.33;25261 B07\
    680.34;25519 B07680.35;28822 B07680.36;29550 B07680.37;28827 B07680.38;29555 B07680.39;31587 B\
    07680.40;31985 B07680.41;32413 B07680.42;32953 B07680.43;33654 B07680.44;34187 B07680.45;3365\
    7 B07680.46;34190 B07680.47;34455 B07680.48;34588 B07680.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06779 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-4588007) 67108864, degreeTerms% "06779 1;06\
    784 -1;17238 -1;17412 -1;19642 -1;19833 -1;19647 -1;19837 -1;23355 -1;23441 -1;24349 -1;24\
    425 -1;27092 -1;27225 -1;27104 -1;27231 -1;31176 -1;31241 -1;25431 -1;25519 -1;29394 -1;29\
    550 -1;29399 -1;29555 -1;31920 -1;31985 -1;32895 -1;32953 -1;34096 -1;34187 -1;34099 -1;34\
    190 -1;34516 -1;34588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06784 B07680.17;17238 B07680.117;17412 B07680.19;19642 B07680.51;19833 B07680.21;19647 B07680.\
    52;19837 B07680.23;23355 B07680.53;23441 B07680.25;24349 B07680.54;24425 B07680.103;27092 B076\
    80.55;27225 B07680.29;27104 B07680.56;27231 B07680.99;31176 B07680.57;31241 B07680.33;25431 B0\
    7680.118;25519 B07680.35;29394 B07680.59;29550 B07680.37;29399 B07680.60;29555 B07680.39;3192\
    0 B07680.61;31985 B07680.41;32895 B07680.62;32953 B07680.43;34096 B07680.63;34187 B07680.45;34\
    099 B07680.64;34190 B07680.47;34516 B07680.65;34588 B07680.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06779 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-18271) 524288, degreeTerms% "06779 1;06783 \
    -1;18501 -1;18780 -1;19642 -1;19833 -1;22832 -1;23107 -1;23355 -1;23441 -1;26143 -1;26364 \
    -1;27092 -1;27225 -1;30650 -1;30705 -1;31176 -1;31241 -1;28690 -1;28822 -1;29394 -1;29550 \
    -1;31532 -1;31587 -1;31920 -1;31985 -1;33576 -1;33654 -1;34096 -1;34187 -1;34417 -1;34455 \
    -1;34516 -1;34588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06783 B07680.17;18501 B07680.66;18780 B07680.20;19642 B07680.51;19833 B07680.21;22832 B07680.6\
    7;23107 B07680.24;23355 B07680.53;23441 B07680.25;26143 B07680.68;26364 B07680.28;27092 B07680\
    .55;27225 B07680.29;30650 B07680.69;30705 B07680.32;31176 B07680.57;31241 B07680.33;28690 B076\
    80.70;28822 B07680.36;29394 B07680.59;29550 B07680.37;31532 B07680.71;31587 B07680.40;31920 B0\
    7680.61;31985 B07680.41;33576 B07680.72;33654 B07680.44;34096 B07680.63;34187 B07680.45;34417 \
    B07680.73;34455 B07680.48;34516 B07680.65;34588 B07680.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06779 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-5752049) 67108864, degreeTerms% "06779 1;06\
    782 -1;18510 -1;18789 -1;19647 -1;19837 -1;22832 -1;23107 -1;23355 -1;23441 -1;26156 -1;26\
    377 -1;27104 -1;27231 -1;30650 -1;30705 -1;31176 -1;31241 -1;28695 -1;28827 -1;29399 -1;29\
    555 -1;31532 -1;31587 -1;31920 -1;31985 -1;33579 -1;33657 -1;34099 -1;34190 -1;34417 -1;34\
    455 -1;34516 -1;34588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06782 B07680.17;18510 B07680.74;18789 B07680.22;19647 B07680.52;19837 B07680.23;22832 B07680.6\
    7;23107 B07680.24;23355 B07680.53;23441 B07680.25;26156 B07680.75;26377 B07680.30;27104 B07680\
    .56;27231 B07680.99;30650 B07680.69;30705 B07680.32;31176 B07680.57;31241 B07680.33;28695 B076\
    80.76;28827 B07680.38;29399 B07680.60;29555 B07680.39;31532 B07680.71;31587 B07680.40;31920 B0\
    7680.61;31985 B07680.41;33579 B07680.77;33657 B07680.46;34099 B07680.64;34190 B07680.47;34417 \
    B07680.73;34455 B07680.48;34516 B07680.65;34588 B07680.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06779 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2027613) 67108864, degreeTerms% "06779 1;06\
    781 -1;21949 -1;22387 -1;24349 -1;24425 -1;26143 -1;26364 -1;27092 -1;27225 -1;26156 -1;26\
    377 -1;27104 -1;27231 -1;30650 -1;30705 -1;31176 -1;31241 -1;32365 -1;32413 -1;32895 -1;32\
    953 -1;33576 -1;33654 -1;34096 -1;34187 -1;33579 -1;33657 -1;34099 -1;34190 -1;34417 -1;34\
    455 -1;34516 -1;34588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06781 B07680.17;21949 B07680.78;22387 B07680.26;24349 B07680.54;24425 B07680.103;26143 B07680.\
    68;26364 B07680.28;27092 B07680.55;27225 B07680.29;26156 B07680.75;26377 B07680.30;27104 B0768\
    0.56;27231 B07680.99;30650 B07680.69;30705 B07680.32;31176 B07680.57;31241 B07680.33;32365 B07\
    680.79;32413 B07680.42;32895 B07680.62;32953 B07680.43;33576 B07680.72;33654 B07680.44;34096 B\
    07680.63;34187 B07680.45;33579 B07680.77;33657 B07680.46;34099 B07680.64;34190 B07680.47;3441\
    7 B07680.73;34455 B07680.48;34516 B07680.65;34588 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06779 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-663297) 16777216, degreeTerms% "06779 1;06780 -\
    1;25077 -1;25261 -1;25431 -1;25519 -1;28690 -1;28822 -1;29394 -1;29550 -1;28695 -1;28827 -1;29\
    399 -1;29555 -1;31532 -1;31587 -1;31920 -1;31985 -1;32365 -1;32413 -1;32895 -1;32953 -1;33576 \
    -1;33654 -1;34096 -1;34187 -1;33579 -1;33657 -1;34099 -1;34190 -1;34417 -1;34455 -1;34516 -1;3\
    4588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06780 B07680.17;25077 B07680.80;25261 B07680.34;25431 B07680.118;25519 B07680.35;28690 B07680.\
    70;28822 B07680.36;29394 B07680.59;29550 B07680.37;28695 B07680.76;28827 B07680.38;29399 B0768\
    0.60;29555 B07680.39;31532 B07680.71;31587 B07680.40;31920 B07680.61;31985 B07680.41;32365 B07\
    680.79;32413 B07680.42;32895 B07680.62;32953 B07680.43;33576 B07680.72;33654 B07680.44;34096 B\
    07680.63;34187 B07680.45;33579 B07680.77;33657 B07680.46;34099 B07680.64;34190 B07680.47;3441\
    7 B07680.73;34455 B07680.48;34516 B07680.65;34588 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03207 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-385307) 33554432, degreeTerms% "03207 1;03211 \
    -1;06792 -1;08105 -1;10634 -1;11523 -1;10676 -1;11568 -1;13991 -1;14366 -1;13023 -1;14524 -1;1\
    4732 -1;15188 -1;14824 -1;15238 -1;15436 -1;15674 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03211 B07680.0;06792 B07680.91;08105 B07680.81;10634 B07680.92;11523 B07680.83;10676 B076\
      80.93;11568 B07680.85;13991 B07680.94;14366 B07680.87;13023 B07680.3;14524 B07680.4;1473\
      2 B07680.7;15188 B07680.8;14824 B07680.95;15238 B07680.12;15436 B07680.121;15674 B07680.\
      16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03207 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (175363) 33554432, degreeTerms% "03207 1;03216 -\
    1;06708 -1;08105 -1;10450 -1;11523 -1;10506 -1;11568 -1;13879 -1;14366 -1;12926 -1;14524 -1;14\
    698 -1;15188 -1;14797 -1;15238 -1;15428 -1;15674 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03216 B07680.0;06708 B07680.17;08105 B07680.81;10450 B07680.82;11523 B07680.83;10506 B076\
      80.84;11568 B07680.85;13879 B07680.86;14366 B07680.87;12926 B07680.2;14524 B07680.4;1469\
      8 B07680.6;15188 B07680.8;14797 B07680.112;15238 B07680.12;15428 B07680.14;15674 B07680.\
      16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03207 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (62407) 16777216, degreeTerms% "03207 1;0321\
    0 -1;08354 -1;10634 -1;10450 -1;11523 -1;10978 -1;13991 -1;13879 -1;14366 -1;11084 -1;1473\
    2 -1;14698 -1;15188 -1;11777 -1;15436 -1;15428 -1;15674 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03210 B07680.0;08354 B07680.97;10450 B07680.82;10634 B07680.92;11523 B07680.83;10978 B076\
      80.98;13879 B07680.86;13991 B07680.94;14366 B07680.87;11084 B07680.5;14698 B07680.6;1473\
      2 B07680.7;15188 B07680.8;11777 B07680.122;15428 B07680.14;15436 B07680.121;15674 B07680\
      .16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03207 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-193383) 16777216, degreeTerms% "03207 1;03209 \
    -1;08408 -1;10676 -1;10506 -1;11568 -1;10978 -1;13991 -1;13879 -1;14366 -1;11110 -1;14824 -1;1\
    4797 -1;15238 -1;11777 -1;15436 -1;15428 -1;15674 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03209 B07680.0;08408 B07680.102;10506 B07680.84;10676 B07680.93;11568 B07680.85;10978 B07680.9\
    8;13879 B07680.86;13991 B07680.94;14366 B07680.87;11110 B07680.9;14797 B07680.112;14824 B07680\
    .95;15238 B07680.12;11777 B07680.122;15428 B07680.14;15436 B07680.121;15674 B07680.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03207 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1436277) 67108864, degreeTerms% "03207 1;0\
    3208 -1;09149 -1;13023 -1;12926 -1;14524 -1;11084 -1;14732 -1;14698 -1;15188 -1;11110 -1;1\
    4824 -1;14797 -1;15238 -1;11777 -1;15436 -1;15428 -1;15674 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03208 B07680.0;09149 B07680.1;12926 B07680.2;13023 B07680.3;14524 B07680.4;11084 B07680.5;1469\
    8 B07680.6;14732 B07680.7;15188 B07680.8;11110 B07680.9;14797 B07680.112;14824 B07680.95;1523\
    8 B07680.12;11777 B07680.122;15428 B07680.14;15436 B07680.121;15674 B07680.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-983891) 67108864, degreeTerms% "06786 1;06\
    792 -1;16637 -1;17413 -1;18777 -1;19834 -1;18783 -1;19838 -1;23108 -1;23442 -1;22394 -1;24\
    427 -1;26363 -1;27228 -1;26374 -1;27234 -1;30706 -1;31242 -1;25263 -1;25521 -1;28825 -1;29\
    553 -1;28830 -1;29558 -1;31588 -1;31986 -1;32414 -1;32954 -1;33655 -1;34188 -1;33658 -1;34\
    191 -1;34456 -1;34589 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06792 B07680.17;16637 B07680.18;17413 B07680.19;18777 B07680.20;19834 B07680.21;18783 B07680.2\
    2;19838 B07680.23;23108 B07680.24;23442 B07680.25;22394 B07680.26;24427 B07680.27;26363 B07680\
    .28;27228 B07680.29;26374 B07680.30;27234 B07680.31;30706 B07680.32;31242 B07680.33;25263 B076\
    80.34;25521 B07680.35;28825 B07680.36;29553 B07680.37;28830 B07680.38;29558 B07680.39;31588 B0\
    7680.40;31986 B07680.41;32414 B07680.42;32954 B07680.43;33655 B07680.44;34188 B07680.45;33658 \
    B07680.46;34191 B07680.47;34456 B07680.48;34589 B07680.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07856
end
end

/- ENReplay.Batches.Degree.B0123 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07872


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-31883) 33554432, degreeTerms% "06786 1;0679\
    1 -1;17244 -1;17413 -1;19643 -1;19834 -1;19648 -1;19838 -1;23356 -1;23442 -1;24357 -1;2442\
    7 -1;27095 -1;27228 -1;27110 -1;27234 -1;31180 -1;31242 -1;25437 -1;25521 -1;29397 -1;2955\
    3 -1;29402 -1;29558 -1;31924 -1;31986 -1;32896 -1;32954 -1;34097 -1;34188 -1;34100 -1;3419\
    1 -1;34517 -1;34589 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06791 B07872.0;17244 B07872.1;17413 B07872.2;19643 B07872.3;19834 B07872.4;19648 B07872.5;1983\
    8 B07872.6;23356 B07872.7;23442 B07872.8;24357 B07872.9;24427 B07872.10;27095 B07872.11;27228 \
    B07872.12;27110 B07872.13;27234 B07872.14;31180 B07872.15;31242 B07872.16;25437 B07872.17;2552\
    1 B07872.18;29397 B07872.19;29553 B07872.20;29402 B07872.21;29558 B07872.22;31924 B07872.23;31\
    986 B07872.24;32896 B07872.25;32954 B07872.26;34097 B07872.27;34188 B07872.28;34100 B07872.29;\
    34191 B07872.30;34517 B07872.31;34589 B07872.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (54761) 8388608, degreeTerms% "06786 1;06790 \
    -1;18498 -1;18777 -1;19643 -1;19834 -1;22833 -1;23108 -1;23356 -1;23442 -1;26142 -1;26363 \
    -1;27095 -1;27228 -1;30654 -1;30706 -1;31180 -1;31242 -1;28693 -1;28825 -1;29397 -1;29553 \
    -1;31536 -1;31588 -1;31924 -1;31986 -1;33577 -1;33655 -1;34097 -1;34188 -1;34418 -1;34456 \
    -1;34517 -1;34589 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06790 B07872.0;18498 B07872.33;18777 B07872.34;19643 B07872.3;19834 B07872.4;22833 B07872\
      .35;23108 B07872.36;23356 B07872.7;23442 B07872.8;26142 B07872.37;26363 B07872.38;27095 \
      B07872.11;27228 B07872.12;30654 B07872.39;30706 B07872.40;31180 B07872.15;31242 B07872.1\
      6;28693 B07872.41;28825 B07872.42;29397 B07872.19;29553 B07872.20;31536 B07872.43;31588 \
      B07872.44;31924 B07872.23;31986 B07872.24;33577 B07872.45;33655 B07872.46;34097 B07872.2\
      7;34188 B07872.28;34418 B07872.47;34456 B07872.48;34517 B07872.31;34589 B07872.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1486053) 67108864, degreeTerms% "06786 1;06\
    789 -1;18504 -1;18783 -1;19648 -1;19838 -1;22833 -1;23108 -1;23356 -1;23442 -1;26153 -1;26\
    374 -1;27110 -1;27234 -1;30654 -1;30706 -1;31180 -1;31242 -1;28698 -1;28830 -1;29402 -1;29\
    558 -1;31536 -1;31588 -1;31924 -1;31986 -1;33580 -1;33658 -1;34100 -1;34191 -1;34418 -1;34\
    456 -1;34517 -1;34589 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06789 B07872.0;18504 B07872.49;18783 B07872.50;19648 B07872.5;19838 B07872.6;22833 B07872\
      .35;23108 B07872.36;23356 B07872.7;23442 B07872.8;26153 B07872.51;26374 B07872.52;27110 \
      B07872.13;27234 B07872.14;30654 B07872.39;30706 B07872.40;31180 B07872.15;31242 B07872.1\
      6;28698 B07872.53;28830 B07872.54;29402 B07872.21;29558 B07872.22;31536 B07872.43;31588 \
      B07872.44;31924 B07872.23;31986 B07872.24;33580 B07872.55;33658 B07872.56;34100 B07872.2\
      9;34191 B07872.30;34418 B07872.47;34456 B07872.48;34517 B07872.31;34589 B07872.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-667747) 33554432, degreeTerms% "06786 1;06788 -\
    1;21956 -1;22394 -1;24357 -1;24427 -1;26142 -1;26363 -1;27095 -1;27228 -1;26153 -1;26374 -1;27\
    110 -1;27234 -1;30654 -1;30706 -1;31180 -1;31242 -1;32366 -1;32414 -1;32896 -1;32954 -1;33577 \
    -1;33655 -1;34097 -1;34188 -1;33580 -1;33658 -1;34100 -1;34191 -1;34418 -1;34456 -1;34517 -1;3\
    4589 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06788 B07872.0;21956 B07872.57;22394 B07872.58;24357 B07872.9;24427 B07872.10;26142 B07872.37;\
    26363 B07872.38;27095 B07872.11;27228 B07872.12;26153 B07872.51;26374 B07872.52;27110 B07872.1\
    3;27234 B07872.14;30654 B07872.39;30706 B07872.40;31180 B07872.15;31242 B07872.16;32366 B07872\
    .59;32414 B07872.60;32896 B07872.25;32954 B07872.26;33577 B07872.45;33655 B07872.46;34097 B078\
    72.27;34188 B07872.28;33580 B07872.55;33658 B07872.56;34100 B07872.29;34191 B07872.30;34418 B0\
    7872.47;34456 B07872.48;34517 B07872.31;34589 B07872.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (593449) 67108864, degreeTerms% "06786 1;0678\
    7 -1;25079 -1;25263 -1;25437 -1;25521 -1;28693 -1;28825 -1;29397 -1;29553 -1;28698 -1;2883\
    0 -1;29402 -1;29558 -1;31536 -1;31588 -1;31924 -1;31986 -1;32366 -1;32414 -1;32896 -1;3295\
    4 -1;33577 -1;33655 -1;34097 -1;34188 -1;33580 -1;33658 -1;34100 -1;34191 -1;34418 -1;3445\
    6 -1;34517 -1;34589 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06787 B07872.0;25079 B07872.61;25263 B07872.62;25437 B07872.17;25521 B07872.18;28693 B078\
      72.41;28825 B07872.42;29397 B07872.19;29553 B07872.20;28698 B07872.53;28830 B07872.54;29\
      402 B07872.21;29558 B07872.22;31536 B07872.43;31588 B07872.44;31924 B07872.23;31986 B078\
      72.24;32366 B07872.59;32414 B07872.60;32896 B07872.25;32954 B07872.26;33577 B07872.45;33\
      655 B07872.46;34097 B07872.27;34188 B07872.28;33580 B07872.55;33658 B07872.56;34100 B078\
      72.29;34191 B07872.30;34418 B07872.47;34456 B07872.48;34517 B07872.31;34589 B07872.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03225 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3204833) 67108864, degreeTerms% "03225 1;03228 \
    -1;06798 -1;08111 -1;10725 -2;11581 -2;14011 -1;14377 -1;12965 -1;14495 -1;14861 -2;15202 -2;1\
    5508 -1;15680 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03228 B07872.63;06798 B07872.64;08111 B07872.65;10725 B07872.66;11581 B07872.67;10725 B07872.6\
    8;11581 B07872.69;14011 B07872.70;14377 B07872.71;12965 B07872.72;14495 B07872.73;14861 B07872\
    .74;15202 B07872.75;14861 B07872.76;15202 B07872.77;15508 B07872.78;15680 B07872.79"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03225 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2140735) 67108864, degreeTerms% "03225 1;03232 \
    -1;06714 -1;08111 -1;10534 -2;11581 -2;13937 -1;14377 -1;12833 -1;14495 -1;14724 -2;15202 -2;1\
    5488 -1;15680 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03232 B07872.63;06714 B07872.0;08111 B07872.65;10534 B07872.80;11581 B07872.67;10534 B078\
      72.81;11581 B07872.69;13937 B07872.82;14377 B07872.71;12833 B07872.83;14495 B07872.73;14\
      724 B07872.84;15202 B07872.75;14724 B07872.85;15202 B07872.77;15488 B07872.86;15680 B078\
      72.79"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03225 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-111133) 8388608, degreeTerms% "03225 1;0322\
    7 -1;08469 -1;10725 -1;10534 -1;11581 -1;11067 -1;14011 -1;13937 -1;14377 -1;11198 -1;1486\
    1 -1;14724 -1;15202 -1;11823 -1;15508 -1;15488 -1;15680 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03227 B07872.87;08469 B07872.88;10534 B07872.80;10725 B07872.66;11581 B07872.67;11067 B07872.8\
    9;13937 B07872.82;14011 B07872.70;14377 B07872.71;11198 B07872.90;14724 B07872.84;14861 B07872\
    .74;15202 B07872.75;11823 B07872.91;15488 B07872.86;15508 B07872.78;15680 B07872.79"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-111133) 8388608, degreeTerms% "03225 1;0322\
    7 -1;08469 -1;10725 -1;10534 -1;11581 -1;11067 -1;14011 -1;13937 -1;14377 -1;11198 -1;1486\
    1 -1;14724 -1;15202 -1;11823 -1;15508 -1;15488 -1;15680 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03225 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3802631) 67108864, degreeTerms% "03225 1;03226 \
    -1;09090 -1;12965 -1;12833 -1;14495 -1;11198 -2;14861 -2;14724 -2;15202 -2;11823 -1;15508 -1;1\
    5488 -1;15680 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03226 B07872.63;09090 B07872.92;12833 B07872.83;12965 B07872.72;14495 B07872.73;11198 B07872.9\
    0;14724 B07872.84;14861 B07872.74;15202 B07872.75;11198 B07872.93;14724 B07872.85;14861 B07872\
    .76;15202 B07872.77;11823 B07872.91;15488 B07872.86;15508 B07872.78;15680 B07872.79"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06793 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-967129) 16777216, degreeTerms% "06793 1;06798 \
    -1;16638 -1;17414 -1;18790 -2;19840 -2;23111 -1;23444 -1;22385 -1;24424 -1;26376 -2;27230 -2;3\
    0707 -1;31243 -1;25264 -1;25522 -1;28831 -2;29559 -2;31589 -1;31987 -1;32415 -1;32955 -1;3365\
    9 -2;34192 -2;34457 -1;34590 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06798 B07872.0;16638 B07872.94;17414 B07872.2;18790 B07872.34;19840 B07872.4;18790 B07872\
      .50;19840 B07872.6;23111 B07872.36;23444 B07872.8;22385 B07872.58;24424 B07872.95;26376 \
      B07872.38;27230 B07872.12;26376 B07872.52;27230 B07872.96;30707 B07872.40;31243 B07872.1\
      6;25264 B07872.62;25522 B07872.18;28831 B07872.42;29559 B07872.20;28831 B07872.54;29559 \
      B07872.22;31589 B07872.44;31987 B07872.24;32415 B07872.60;32955 B07872.26;33659 B07872.4\
      6;34192 B07872.28;33659 B07872.56;34192 B07872.30;34457 B07872.48;34590 B07872.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06793 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1274177) 16777216, degreeTerms% "06793 1;0\
    6797 -1;17245 -1;17414 -1;19654 -2;19840 -2;23363 -1;23444 -1;24348 -1;24424 -1;27103 -2;2\
    7230 -2;31181 -1;31243 -1;25444 -1;25522 -1;29403 -2;29559 -2;31925 -1;31987 -1;32897 -1;3\
    2955 -1;34101 -2;34192 -2;34518 -1;34590 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06797 B07872.0;17245 B07872.1;17414 B07872.2;19654 B07872.3;19840 B07872.4;19654 B07872.5;1984\
    0 B07872.6;23363 B07872.7;23444 B07872.8;24348 B07872.9;24424 B07872.95;27103 B07872.11;27230 \
    B07872.12;27103 B07872.13;27230 B07872.96;31181 B07872.15;31243 B07872.16;25444 B07872.17;2552\
    2 B07872.18;29403 B07872.19;29559 B07872.20;29403 B07872.21;29559 B07872.22;31925 B07872.23;31\
    987 B07872.24;32897 B07872.25;32955 B07872.26;34101 B07872.27;34192 B07872.28;34101 B07872.29;\
    34192 B07872.30;34518 B07872.31;34590 B07872.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06793 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2263) 262144, degreeTerms% "06793 1;06796 \
    -1;18511 -1;18790 -1;19654 -1;19840 -1;22836 -1;23111 -1;23363 -1;23444 -1;26155 -1;26376 \
    -1;27103 -1;27230 -1;30655 -1;30707 -1;31181 -1;31243 -1;28699 -1;28831 -1;29403 -1;29559 \
    -1;31537 -1;31589 -1;31925 -1;31987 -1;33581 -1;33659 -1;34101 -1;34192 -1;34419 -1;34457 \
    -1;34518 -1;34590 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06796 B07872.97;18511 B07872.33;18790 B07872.34;19654 B07872.3;19840 B07872.4;22836 B07872.35;\
    23111 B07872.36;23363 B07872.7;23444 B07872.8;26155 B07872.37;26376 B07872.38;27103 B07872.11;\
    27230 B07872.12;30655 B07872.39;30707 B07872.40;31181 B07872.15;31243 B07872.16;28699 B07872.4\
    1;28831 B07872.42;29403 B07872.19;29559 B07872.20;31537 B07872.43;31589 B07872.44;31925 B07872\
    .23;31987 B07872.24;33581 B07872.45;33659 B07872.46;34101 B07872.27;34192 B07872.28;34419 B078\
    72.47;34457 B07872.48;34518 B07872.31;34590 B07872.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2263) 262144, degreeTerms% "06793 1;06796 \
    -1;18511 -1;18790 -1;19654 -1;19840 -1;22836 -1;23111 -1;23363 -1;23444 -1;26155 -1;26376 \
    -1;27103 -1;27230 -1;30655 -1;30707 -1;31181 -1;31243 -1;28699 -1;28831 -1;29403 -1;29559 \
    -1;31537 -1;31589 -1;31925 -1;31987 -1;33581 -1;33659 -1;34101 -1;34192 -1;34419 -1;34457 \
    -1;34518 -1;34590 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06793 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1601377) 33554432, degreeTerms% "06793 1;0\
    6795 -1;21947 -1;22385 -1;24348 -1;24424 -1;26155 -2;26376 -2;27103 -2;27230 -2;30655 -1;3\
    0707 -1;31181 -1;31243 -1;32367 -1;32415 -1;32897 -1;32955 -1;33581 -2;33659 -2;34101 -2;3\
    4192 -2;34419 -1;34457 -1;34518 -1;34590 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06795 B07872.0;21947 B07872.57;22385 B07872.58;24348 B07872.9;24424 B07872.95;26155 B07872.37;\
    26376 B07872.38;27103 B07872.11;27230 B07872.12;26155 B07872.51;26376 B07872.52;27103 B07872.1\
    3;27230 B07872.96;30655 B07872.39;30707 B07872.40;31181 B07872.15;31243 B07872.16;32367 B07872\
    .59;32415 B07872.60;32897 B07872.25;32955 B07872.26;33581 B07872.45;33659 B07872.46;34101 B078\
    72.27;34192 B07872.28;33581 B07872.55;33659 B07872.56;34101 B07872.29;34192 B07872.30;34419 B0\
    7872.47;34457 B07872.48;34518 B07872.31;34590 B07872.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06793 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-9932893) 67108864, degreeTerms% "06793 1;0\
    6794 -1;25080 -1;25264 -1;25444 -1;25522 -1;28699 -2;28831 -2;29403 -2;29559 -2;31537 -1;3\
    1589 -1;31925 -1;31987 -1;32367 -1;32415 -1;32897 -1;32955 -1;33581 -2;33659 -2;34101 -2;3\
    4192 -2;34419 -1;34457 -1;34518 -1;34590 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06794 B07872.0;25080 B07872.61;25264 B07872.62;25444 B07872.17;25522 B07872.18;28699 B078\
      72.41;28831 B07872.42;29403 B07872.19;29559 B07872.20;28699 B07872.53;28831 B07872.54;29\
      403 B07872.21;29559 B07872.22;31537 B07872.43;31589 B07872.44;31925 B07872.23;31987 B078\
      72.24;32367 B07872.59;32415 B07872.60;32897 B07872.25;32955 B07872.26;33581 B07872.45;33\
      659 B07872.46;34101 B07872.27;34192 B07872.28;33581 B07872.55;33659 B07872.56;34101 B078\
      72.29;34192 B07872.30;34419 B07872.47;34457 B07872.48;34518 B07872.31;34590 B07872.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07888


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03253 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2890351) 67108864, degreeTerms% "03253 1;03256 \
    -1;06804 -1;08131 -1;10683 -2;11593 -2;14017 -1;14387 -1;12984 -1;14530 -1;14810 -2;15231 -2;1\
    5448 -1;15691 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03256 B07872.63;06804 B07872.64;08131 B07872.65;10683 B07872.66;11593 B07872.67;10683 B07872.6\
    8;11593 B07872.69;14017 B07872.70;14387 B07872.71;12984 B07872.72;14530 B07872.73;14810 B07872\
    .74;15231 B07872.75;14810 B07872.76;15231 B07872.77;15448 B07872.78;15691 B07872.79"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03253 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (139987) 33554432, degreeTerms% "03253 1;0326\
    0 -1;06739 -1;08131 -1;10555 -2;11593 -2;13956 -1;14387 -1;12871 -1;14530 -1;14756 -2;1523\
    1 -2;15441 -1;15691 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03260 B07872.63;06739 B07872.0;08131 B07872.65;10555 B07872.80;11593 B07872.67;10555 B078\
      72.81;11593 B07872.69;13956 B07872.82;14387 B07872.71;12871 B07872.83;14530 B07872.73;14\
      756 B07872.84;15231 B07872.75;14756 B07872.85;15231 B07872.77;15441 B07872.98;15691 B078\
      72.79"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03253 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-607283) 67108864, degreeTerms% "03253 1;03255 -\
    1;08415 -1;10683 -1;10555 -1;11593 -1;10991 -1;14017 -1;13956 -1;14387 -1;11097 -1;14810 -1;14\
    756 -1;15231 -1;11783 -1;15448 -1;15441 -1;15691 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03255 B07872.87;08415 B07872.88;10555 B07872.80;10683 B07872.66;11593 B07872.67;10991 B07872.8\
    9;13956 B07872.82;14017 B07872.70;14387 B07872.71;11097 B07872.90;14756 B07872.84;14810 B07872\
    .74;15231 B07872.75;11783 B07872.91;15441 B07872.98;15448 B07872.78;15691 B07872.79"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-607283) 67108864, degreeTerms% "03253 1;03255 -\
    1;08415 -1;10683 -1;10555 -1;11593 -1;10991 -1;14017 -1;13956 -1;14387 -1;11097 -1;14810 -1;14\
    756 -1;15231 -1;11783 -1;15448 -1;15441 -1;15691 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03253 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-688441) 33554432, degreeTerms% "03253 1;03254 -\
    1;09107 -1;12984 -1;12871 -1;14530 -1;11097 -2;14810 -2;14756 -2;15231 -2;11783 -1;15448 -1;15\
    441 -1;15691 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03254 B07872.63;09107 B07872.92;12871 B07872.83;12984 B07872.72;14530 B07872.73;11097 B07872.9\
    0;14756 B07872.84;14810 B07872.74;15231 B07872.75;11097 B07872.93;14756 B07872.85;14810 B07872\
    .76;15231 B07872.77;11783 B07872.91;15441 B07872.98;15448 B07872.78;15691 B07872.79"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06799 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (10999) 67108864, degreeTerms% "06799 1;0680\
    4 -1;16639 -1;17416 -1;18784 -2;19841 -2;23112 -1;23445 -1;22388 -1;24428 -1;26373 -2;2723\
    3 -2;30708 -1;31244 -1;25266 -1;25524 -1;28834 -2;29562 -2;31590 -1;31988 -1;32416 -1;3295\
    6 -1;33660 -2;34193 -2;34458 -1;34591 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06804 B07872.0;16639 B07872.94;17416 B07872.2;18784 B07872.34;19841 B07872.4;18784 B07872\
      .50;19841 B07872.6;23112 B07872.36;23445 B07872.8;22388 B07872.58;24428 B07872.95;26373 \
      B07872.38;27233 B07872.12;26373 B07872.52;27233 B07872.96;30708 B07872.40;31244 B07872.1\
      6;25266 B07872.62;25524 B07872.18;28834 B07872.42;29562 B07872.20;28834 B07872.54;29562 \
      B07872.22;31590 B07872.44;31988 B07872.24;32416 B07872.60;32956 B07872.26;33660 B07872.4\
      6;34193 B07872.28;33660 B07872.56;34193 B07872.30;34458 B07872.48;34591 B07872.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06799 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-428967) 33554432, degreeTerms% "06799 1;06803 -\
    1;17249 -1;17416 -1;19655 -2;19841 -2;23364 -1;23445 -1;24352 -1;24428 -1;27106 -2;27233 -2;31\
    183 -1;31244 -1;25447 -1;25524 -1;29406 -2;29562 -2;31927 -1;31988 -1;32898 -1;32956 -1;34102 \
    -2;34193 -2;34519 -1;34591 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06803 B07872.0;17249 B07872.1;17416 B07872.2;19655 B07872.3;19841 B07872.4;19655 B07872.5;1984\
    1 B07872.6;23364 B07872.7;23445 B07872.8;24352 B07872.9;24428 B07872.95;27106 B07872.11;27233 \
    B07872.12;27106 B07872.13;27233 B07872.96;31183 B07872.15;31244 B07872.16;25447 B07872.17;2552\
    4 B07872.18;29406 B07872.19;29562 B07872.20;29406 B07872.21;29562 B07872.22;31927 B07872.23;31\
    988 B07872.24;32898 B07872.25;32956 B07872.26;34102 B07872.27;34193 B07872.28;34102 B07872.29;\
    34193 B07872.30;34519 B07872.31;34591 B07872.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06799 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-126345) 16777216, degreeTerms% "06799 1;06802 -\
    1;18505 -1;18784 -1;19655 -1;19841 -1;22837 -1;23112 -1;23364 -1;23445 -1;26152 -1;26373 -1;27\
    106 -1;27233 -1;30657 -1;30708 -1;31183 -1;31244 -1;28702 -1;28834 -1;29406 -1;29562 -1;31539 \
    -1;31590 -1;31927 -1;31988 -1;33582 -1;33660 -1;34102 -1;34193 -1;34420 -1;34458 -1;34519 -1;3\
    4591 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06802 B07872.97;18505 B07872.33;18784 B07872.34;19655 B07872.3;19841 B07872.4;22837 B07872.35;\
    23112 B07872.36;23364 B07872.7;23445 B07872.8;26152 B07872.37;26373 B07872.38;27106 B07872.11;\
    27233 B07872.12;30657 B07872.39;30708 B07872.40;31183 B07872.15;31244 B07872.16;28702 B07872.4\
    1;28834 B07872.42;29406 B07872.19;29562 B07872.20;31539 B07872.43;31590 B07872.44;31927 B07872\
    .23;31988 B07872.24;33582 B07872.45;33660 B07872.46;34102 B07872.27;34193 B07872.28;34420 B078\
    72.47;34458 B07872.48;34519 B07872.31;34591 B07872.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-126345) 16777216, degreeTerms% "06799 1;06802 -\
    1;18505 -1;18784 -1;19655 -1;19841 -1;22837 -1;23112 -1;23364 -1;23445 -1;26152 -1;26373 -1;27\
    106 -1;27233 -1;30657 -1;30708 -1;31183 -1;31244 -1;28702 -1;28834 -1;29406 -1;29562 -1;31539 \
    -1;31590 -1;31927 -1;31988 -1;33582 -1;33660 -1;34102 -1;34193 -1;34420 -1;34458 -1;34519 -1;3\
    4591 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06799 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-40291) 2097152, degreeTerms% "06799 1;0680\
    1 -1;21950 -1;22388 -1;24352 -1;24428 -1;26152 -2;26373 -2;27106 -2;27233 -2;30657 -1;3070\
    8 -1;31183 -1;31244 -1;32368 -1;32416 -1;32898 -1;32956 -1;33582 -2;33660 -2;34102 -2;3419\
    3 -2;34420 -1;34458 -1;34519 -1;34591 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06801 B07872.0;21950 B07872.57;22388 B07872.58;24352 B07872.9;24428 B07872.95;26152 B07872.37;\
    26373 B07872.38;27106 B07872.11;27233 B07872.12;26152 B07872.51;26373 B07872.52;27106 B07872.1\
    3;27233 B07872.96;30657 B07872.39;30708 B07872.40;31183 B07872.15;31244 B07872.16;32368 B07872\
    .59;32416 B07872.60;32898 B07872.25;32956 B07872.26;33582 B07872.45;33660 B07872.46;34102 B078\
    72.27;34193 B07872.28;33582 B07872.55;33660 B07872.56;34102 B07872.29;34193 B07872.30;34420 B0\
    7872.47;34458 B07872.48;34519 B07872.31;34591 B07872.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06799 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2201345) 67108864, degreeTerms% "06799 1;0\
    6800 -1;25082 -1;25266 -1;25447 -1;25524 -1;28702 -2;28834 -2;29406 -2;29562 -2;31539 -1;3\
    1590 -1;31927 -1;31988 -1;32368 -1;32416 -1;32898 -1;32956 -1;33582 -2;33660 -2;34102 -2;3\
    4193 -2;34420 -1;34458 -1;34519 -1;34591 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06800 B07872.0;25082 B07872.61;25266 B07872.62;25447 B07872.17;25524 B07872.18;28702 B078\
      72.41;28834 B07872.42;29406 B07872.19;29562 B07872.20;28702 B07872.53;28834 B07872.54;29\
      406 B07872.21;29562 B07872.22;31539 B07872.43;31590 B07872.44;31927 B07872.23;31988 B078\
      72.24;32368 B07872.59;32416 B07872.60;32898 B07872.25;32956 B07872.26;33582 B07872.45;33\
      660 B07872.46;34102 B07872.27;34193 B07872.28;33582 B07872.55;33660 B07872.56;34102 B078\
      72.29;34193 B07872.30;34420 B07872.47;34458 B07872.48;34519 B07872.31;34591 B07872.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03269 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-795119) 67108864, degreeTerms% "03269 1;03272 \
    -1;06810 -1;08136 -1;10662 -2;11600 -2;14030 -1;14393 -1;13029 -1;14535 -1;14785 -2;15255 -2;1\
    5424 -1;15697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03272 B07872.63;06810 B07872.64;08136 B07872.65;10662 B07872.66;11600 B07872.67;10662 B07872.6\
    8;11600 B07872.69;14030 B07872.70;14393 B07872.71;13029 B07872.72;14535 B07872.99;14785 B07872\
    .74;15255 B07872.75;14785 B07872.76;15255 B07872.77;15424 B07872.78;15697 B07872.79"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03269 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-237759) 8388608, degreeTerms% "03269 1;03273 -\
    1;06809 -1;08136 -1;10660 -2;11600 -2;14029 -1;14393 -1;13027 -1;14535 -1;14783 -2;15255 -2;15\
    423 -1;15697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03273 B07872.63;06809 B07872.0;08136 B07872.65;10660 B07872.80;11600 B07872.67;10660 B078\
      72.81;11600 B07872.69;14029 B07872.82;14393 B07872.71;13027 B07872.83;14535 B07872.99;14\
      783 B07872.100;15255 B07872.75;14783 B07872.101;15255 B07872.77;15423 B07872.98;15697 B0\
      7872.79"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03269 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-508421) 67108864, degreeTerms% "03269 1;03271 \
    -1;08396 -1;10662 -1;10660 -1;11600 -1;10973 -1;14030 -1;14029 -1;14393 -1;11078 -1;14785 -1;1\
    4783 -1;15255 -1;11773 -1;15424 -1;15423 -1;15697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03271 B07872.87;08396 B07872.88;10660 B07872.80;10662 B07872.66;11600 B07872.67;10973 B07872.8\
    9;14029 B07872.82;14030 B07872.70;14393 B07872.71;11078 B07872.90;14783 B07872.100;14785 B0787\
    2.74;15255 B07872.75;11773 B07872.91;15423 B07872.98;15424 B07872.78;15697 B07872.79"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-508421) 67108864, degreeTerms% "03269 1;03271 \
    -1;08396 -1;10662 -1;10660 -1;11600 -1;10973 -1;14030 -1;14029 -1;14393 -1;11078 -1;14785 -1;1\
    4783 -1;15255 -1;11773 -1;15424 -1;15423 -1;15697 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03269 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-779959) 67108864, degreeTerms% "03269 1;03270 \
    -1;09144 -1;13029 -1;13027 -1;14535 -1;11078 -2;14785 -2;14783 -2;15255 -2;11773 -1;15424 -1;1\
    5423 -1;15697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03270 B07872.63;09144 B07872.92;13027 B07872.83;13029 B07872.72;14535 B07872.99;11078 B07872.9\
    0;14783 B07872.100;14785 B07872.74;15255 B07872.75;11078 B07872.93;14783 B07872.101;14785 B078\
    72.76;15255 B07872.77;11773 B07872.91;15423 B07872.98;15424 B07872.78;15697 B07872.79"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07904


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06805 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-146003) 67108864, degreeTerms% "06805 1;06810 -\
    1;16640 -1;17417 -1;18781 -2;19842 -2;23114 -1;23446 -1;22395 -1;24429 -1;26372 -2;27237 -2;30\
    709 -1;31245 -1;25269 -1;25527 -1;28840 -2;29568 -2;31591 -1;31989 -1;32417 -1;32957 -1;33661 \
    -2;34194 -2;34459 -1;34592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06810 B07872.0;16640 B07872.94;17417 B07872.2;18781 B07872.34;19842 B07872.4;18781 B07872\
      .50;19842 B07872.6;23114 B07872.36;23446 B07872.8;22395 B07872.58;24429 B07872.10;26372 \
      B07872.38;27237 B07872.12;26372 B07872.52;27237 B07872.96;30709 B07872.40;31245 B07872.1\
      6;25269 B07872.62;25527 B07872.18;28840 B07872.42;29568 B07872.20;28840 B07872.54;29568 \
      B07872.22;31591 B07872.44;31989 B07872.24;32417 B07872.60;32957 B07872.26;33661 B07872.4\
      6;34194 B07872.28;33661 B07872.56;34194 B07872.30;34459 B07872.48;34592 B07872.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06805 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1136559) 67108864, degreeTerms% "06805 1;06809 \
    -1;17253 -1;17417 -1;19657 -2;19842 -2;23366 -1;23446 -1;24363 -1;24429 -1;27115 -2;27237 -2;3\
    1184 -1;31245 -1;25450 -1;25527 -1;29412 -2;29568 -2;31928 -1;31989 -1;32899 -1;32957 -1;3410\
    3 -2;34194 -2;34520 -1;34592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06809 B07872.0;17253 B07872.102;17417 B07872.2;19657 B07872.3;19842 B07872.4;19657 B07872\
      .5;19842 B07872.6;23366 B07872.7;23446 B07872.8;24363 B07872.9;24429 B07872.10;27115 B07\
      872.11;27237 B07872.12;27115 B07872.13;27237 B07872.96;31184 B07872.15;31245 B07872.16;2\
      5450 B07872.103;25527 B07872.18;29412 B07872.19;29568 B07872.20;29412 B07872.21;29568 B0\
      7872.22;31928 B07872.23;31989 B07872.24;32899 B07872.25;32957 B07872.26;34103 B07872.27;\
      34194 B07872.28;34103 B07872.29;34194 B07872.30;34520 B07872.31;34592 B07872.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06805 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (15739) 4194304, degreeTerms% "06805 1;06808 \
    -1;18502 -1;18781 -1;19657 -1;19842 -1;22839 -1;23114 -1;23366 -1;23446 -1;26151 -1;26372 \
    -1;27115 -1;27237 -1;30658 -1;30709 -1;31184 -1;31245 -1;28708 -1;28840 -1;29412 -1;29568 \
    -1;31540 -1;31591 -1;31928 -1;31989 -1;33583 -1;33661 -1;34103 -1;34194 -1;34421 -1;34459 \
    -1;34520 -1;34592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06808 B07872.97;18502 B07872.33;18781 B07872.34;19657 B07872.3;19842 B07872.4;22839 B07872.35;\
    23114 B07872.36;23366 B07872.7;23446 B07872.8;26151 B07872.37;26372 B07872.38;27115 B07872.11;\
    27237 B07872.12;30658 B07872.39;30709 B07872.40;31184 B07872.15;31245 B07872.16;28708 B07872.4\
    1;28840 B07872.42;29412 B07872.19;29568 B07872.20;31540 B07872.43;31591 B07872.44;31928 B07872\
    .23;31989 B07872.24;33583 B07872.45;33661 B07872.46;34103 B07872.27;34194 B07872.28;34421 B078\
    72.47;34459 B07872.48;34520 B07872.31;34592 B07872.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (15739) 4194304, degreeTerms% "06805 1;06808 \
    -1;18502 -1;18781 -1;19657 -1;19842 -1;22839 -1;23114 -1;23366 -1;23446 -1;26151 -1;26372 \
    -1;27115 -1;27237 -1;30658 -1;30709 -1;31184 -1;31245 -1;28708 -1;28840 -1;29412 -1;29568 \
    -1;31540 -1;31591 -1;31928 -1;31989 -1;33583 -1;33661 -1;34103 -1;34194 -1;34421 -1;34459 \
    -1;34520 -1;34592 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06805 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-49305) 4194304, degreeTerms% "06805 1;0680\
    7 -1;21957 -1;22395 -1;24363 -1;24429 -1;26151 -2;26372 -2;27115 -2;27237 -2;30658 -1;3070\
    9 -1;31184 -1;31245 -1;32369 -1;32417 -1;32899 -1;32957 -1;33583 -2;33661 -2;34103 -2;3419\
    4 -2;34421 -1;34459 -1;34520 -1;34592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06807 B07872.0;21957 B07872.57;22395 B07872.58;24363 B07872.9;24429 B07872.10;26151 B07872.37;\
    26372 B07872.38;27115 B07872.11;27237 B07872.12;26151 B07872.51;26372 B07872.52;27115 B07872.1\
    3;27237 B07872.96;30658 B07872.39;30709 B07872.40;31184 B07872.15;31245 B07872.16;32369 B07872\
    .59;32417 B07872.60;32899 B07872.25;32957 B07872.26;33583 B07872.45;33661 B07872.46;34103 B078\
    72.27;34194 B07872.28;33583 B07872.55;33661 B07872.56;34103 B07872.29;34194 B07872.30;34421 B0\
    7872.47;34459 B07872.48;34520 B07872.31;34592 B07872.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06805 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (423965) 33554432, degreeTerms% "06805 1;0680\
    6 -1;25085 -1;25269 -1;25450 -1;25527 -1;28708 -2;28840 -2;29412 -2;29568 -2;31540 -1;3159\
    1 -1;31928 -1;31989 -1;32369 -1;32417 -1;32899 -1;32957 -1;33583 -2;33661 -2;34103 -2;3419\
    4 -2;34421 -1;34459 -1;34520 -1;34592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06806 B07872.0;25085 B07872.61;25269 B07872.62;25450 B07872.103;25527 B07872.18;28708 B07872.4\
    1;28840 B07872.42;29412 B07872.19;29568 B07872.20;28708 B07872.53;28840 B07872.54;29412 B07872\
    .21;29568 B07872.22;31540 B07872.43;31591 B07872.44;31928 B07872.23;31989 B07872.24;32369 B078\
    72.59;32417 B07872.60;32899 B07872.25;32957 B07872.26;33583 B07872.45;33661 B07872.46;34103 B0\
    7872.27;34194 B07872.28;33583 B07872.55;33661 B07872.56;34103 B07872.29;34194 B07872.30;34421 \
    B07872.47;34459 B07872.48;34520 B07872.31;34592 B07872.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03281 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-506299) 67108864, degreeTerms% "03281 1;03284 -\
    1;06816 -1;08140 -1;10732 -2;11610 -2;14056 -1;14402 -1;13194 -1;14541 -1;14886 -2;15263 -2;15\
    514 -1;15703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03284 B07872.104;06816 B07872.105;08140 B07872.106;10732 B07872.107;11610 B07872.108;10732 B07\
    872.109;11610 B07872.110;14056 B07872.111;14402 B07872.112;13194 B07872.113;14541 B07872.114;1\
    4886 B07872.115;15263 B07872.116;14886 B07872.117;15263 B07872.118;15514 B07872.119;15703 B078\
    72.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03281 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-153119) 16777216, degreeTerms% "03281 1;03285 -\
    1;06815 -1;08140 -1;10731 -2;11610 -2;14055 -1;14402 -1;13192 -1;14541 -1;14885 -2;15263 -2;15\
    513 -1;15703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03285 B07872.104;06815 B07872.121;08140 B07872.106;10731 B07872.122;11610 B07872.108;10731 B07\
    872.123;11610 B07872.110;14055 B07872.124;14402 B07872.112;13192 B07872.125;14541 B07872.114;1\
    4885 B07872.126;15263 B07872.116;14885 B07872.127;15263 B07872.118;15513 B07872.128;15703 B078\
    72.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03281 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-590311) 67108864, degreeTerms% "03281 1;03283 -\
    1;09032 -1;10732 -1;10731 -1;11610 -1;13393 -1;14056 -1;14055 -1;14402 -1;14028 -1;14886 -1;14\
    885 -1;15263 -1;15426 -1;15514 -1;15513 -1;15703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03283 B07872.129;09032 B07872.130;10731 B07872.122;10732 B07872.107;11610 B07872.108;13393 B07\
    872.131;14055 B07872.124;14056 B07872.111;14402 B07872.112;14028 B07872.132;14885 B07872.126;1\
    4886 B07872.115;15263 B07872.116;15426 B07872.133;15513 B07872.128;15514 B07872.119;15703 B078\
    72.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-590311) 67108864, degreeTerms% "03281 1;03283 -\
    1;09032 -1;10732 -1;10731 -1;11610 -1;13393 -1;14056 -1;14055 -1;14402 -1;14028 -1;14886 -1;14\
    885 -1;15263 -1;15426 -1;15514 -1;15513 -1;15703 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03281 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-703141) 67108864, degreeTerms% "03281 1;03282 \
    -1;12087 -1;13194 -1;13192 -1;14541 -1;14028 -2;14886 -2;14885 -2;15263 -2;15426 -1;15514 -1;1\
    5513 -1;15703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03282 B07872.104;12087 B07872.134;13192 B07872.125;13194 B07872.113;14541 B07872.114;14028 B07\
    872.132;14885 B07872.126;14886 B07872.115;15263 B07872.116;14028 B07872.135;14885 B07872.127;1\
    4886 B07872.117;15263 B07872.118;15426 B07872.133;15513 B07872.128;15514 B07872.119;15703 B078\
    72.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06811 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-35161) 2097152, degreeTerms% "06811 1;0681\
    6 -1;16641 -1;17418 -1;18791 -2;19844 -2;23118 -1;23448 -1;22444 -1;24431 -1;26382 -2;2723\
    9 -2;30710 -1;31246 -1;25270 -1;25528 -1;28841 -2;29569 -2;31592 -1;31990 -1;32476 -1;3302\
    7 -1;33753 -2;34300 -2;34532 -1;34643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06816 B07872.121;16641 B07872.136;17418 B07872.137;18791 B07872.138;19844 B07872.139;18791 B07\
    872.140;19844 B07872.141;23118 B07872.142;23448 B07872.143;22444 B07872.144;24431 B07872.145;2\
    6382 B07872.146;27239 B07872.147;26382 B07872.148;27239 B07872.149;30710 B07872.150;31246 B078\
    72.151;25270 B07872.152;25528 B07872.153;28841 B07872.154;29569 B07872.155;28841 B07872.156;29\
    569 B07872.157;31592 B07872.158;31990 B07872.159;32476 B07872.160;33027 B07872.161;33753 B0787\
    2.162;34300 B07872.163;33753 B07872.164;34300 B07872.165;34532 B07872.166;34643 B07872.167"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06811 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-272527) 16777216, degreeTerms% "06811 1;06815 \
    -1;17254 -1;17418 -1;19660 -2;19844 -2;23370 -1;23448 -1;24364 -1;24431 -1;27118 -2;27239 -2;3\
    1185 -1;31246 -1;25451 -1;25528 -1;29413 -2;29569 -2;31929 -1;31990 -1;32958 -1;33027 -1;3419\
    5 -2;34300 -2;34593 -1;34643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06815 B07872.121;17254 B07872.168;17418 B07872.137;19660 B07872.169;19844 B07872.139;19660 B07\
    872.170;19844 B07872.141;23370 B07872.171;23448 B07872.143;24364 B07872.172;24431 B07872.145;2\
    7118 B07872.173;27239 B07872.147;27118 B07872.174;27239 B07872.149;31185 B07872.175;31246 B078\
    72.151;25451 B07872.176;25528 B07872.153;29413 B07872.177;29569 B07872.155;29413 B07872.178;29\
    569 B07872.157;31929 B07872.179;31990 B07872.159;32958 B07872.180;33027 B07872.161;34195 B0787\
    2.181;34300 B07872.163;34195 B07872.182;34300 B07872.165;34593 B07872.183;34643 B07872.167"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06811 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-133613) 8388608, degreeTerms% "06811 1;06814 -\
    1;18567 -1;18791 -1;19660 -1;19844 -1;22843 -1;23118 -1;23370 -1;23448 -1;26227 -1;26382 -1;27\
    118 -1;27239 -1;30659 -1;30710 -1;31185 -1;31246 -1;28709 -1;28841 -1;29413 -1;29569 -1;31541 \
    -1;31592 -1;31929 -1;31990 -1;33662 -1;33753 -1;34195 -1;34300 -1;34460 -1;34532 -1;34593 -1;3\
    4643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06814 B07872.184;18567 B07872.185;18791 B07872.138;19660 B07872.169;19844 B07872.139;22843 B07\
    872.186;23118 B07872.142;23370 B07872.171;23448 B07872.143;26227 B07872.187;26382 B07872.146;2\
    7118 B07872.173;27239 B07872.147;30659 B07872.188;30710 B07872.150;31185 B07872.175;31246 B078\
    72.151;28709 B07872.189;28841 B07872.154;29413 B07872.177;29569 B07872.155;31541 B07872.190;31\
    592 B07872.158;31929 B07872.179;31990 B07872.159;33662 B07872.191;33753 B07872.162;34195 B0787\
    2.181;34300 B07872.163;34460 B07872.192;34532 B07872.166;34593 B07872.183;34643 B07872.167"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-133613) 8388608, degreeTerms% "06811 1;06814 -\
    1;18567 -1;18791 -1;19660 -1;19844 -1;22843 -1;23118 -1;23370 -1;23448 -1;26227 -1;26382 -1;27\
    118 -1;27239 -1;30659 -1;30710 -1;31185 -1;31246 -1;28709 -1;28841 -1;29413 -1;29569 -1;31541 \
    -1;31592 -1;31929 -1;31990 -1;33662 -1;33753 -1;34195 -1;34300 -1;34460 -1;34532 -1;34593 -1;3\
    4643 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06811 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-427227) 33554432, degreeTerms% "06811 1;06813 \
    -1;21997 -1;22444 -1;24364 -1;24431 -1;26227 -2;26382 -2;27118 -2;27239 -2;30659 -1;30710 -1;3\
    1185 -1;31246 -1;32418 -1;32476 -1;32958 -1;33027 -1;33662 -2;33753 -2;34195 -2;34300 -2;3446\
    0 -1;34532 -1;34593 -1;34643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06813 B07872.121;21997 B07872.193;22444 B07872.144;24364 B07872.172;24431 B07872.145;26227 B07\
    872.187;26382 B07872.146;27118 B07872.173;27239 B07872.147;26227 B07872.194;26382 B07872.148;2\
    7118 B07872.174;27239 B07872.149;30659 B07872.188;30710 B07872.150;31185 B07872.175;31246 B078\
    72.151;32418 B07872.195;32476 B07872.160;32958 B07872.180;33027 B07872.161;33662 B07872.191;33\
    753 B07872.162;34195 B07872.181;34300 B07872.163;33662 B07872.196;33753 B07872.164;34195 B0787\
    2.182;34300 B07872.165;34460 B07872.192;34532 B07872.166;34593 B07872.183;34643 B07872.167"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07920


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06811 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1464573) 67108864, degreeTerms% "06811 1;06812 \
    -1;25086 -1;25270 -1;25451 -1;25528 -1;28709 -2;28841 -2;29413 -2;29569 -2;31541 -1;31592 -1;3\
    1929 -1;31990 -1;32418 -1;32476 -1;32958 -1;33027 -1;33662 -2;33753 -2;34195 -2;34300 -2;3446\
    0 -1;34532 -1;34593 -1;34643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06812 B07872.121;25086 B07872.197;25270 B07872.152;25451 B07872.176;25528 B07872.153;28709 B07\
    872.189;28841 B07872.154;29413 B07872.177;29569 B07872.155;28709 B07872.198;28841 B07872.156;2\
    9413 B07872.178;29569 B07872.157;31541 B07872.190;31592 B07872.158;31929 B07872.179;31990 B078\
    72.159;32418 B07872.195;32476 B07872.160;32958 B07872.180;33027 B07872.161;33662 B07872.191;33\
    753 B07872.162;34195 B07872.181;34300 B07872.163;33662 B07872.196;33753 B07872.164;34195 B0787\
    2.182;34300 B07872.165;34460 B07872.192;34532 B07872.166;34593 B07872.183;34643 B07872.167"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03301 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1784405) 67108864, degreeTerms% "03301 1;03306 \
    -1;06823 -1;08146 -1;10737 -1;11616 -1;10744 -1;11623 -1;14063 -1;14408 -1;13201 -1;14547 -1;1\
    4891 -1;15270 -1;14912 -1;15277 -1;15526 -1;15715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03306 B07872.104;06823 B07872.121;08146 B07872.106;10737 B07872.122;11616 B07872.108;10744 B07\
    872.123;11623 B07872.110;14063 B07872.124;14408 B07872.112;13201 B07872.125;14547 B07872.199;1\
    4891 B07872.126;15270 B07872.116;14912 B07872.127;15277 B07872.200;15526 B07872.128;15715 B078\
    72.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03301 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-299975) 67108864, degreeTerms% "03301 1;03305 -\
    1;06841 -1;08146 -1;10764 -1;11616 -1;10771 -1;11623 -1;14081 -1;14408 -1;13224 -1;14547 -1;14\
    918 -1;15270 -1;14932 -1;15277 -1;15538 -1;15715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03305 B07872.104;06841 B07872.105;08146 B07872.106;10764 B07872.107;11616 B07872.108;10771 B07\
    872.109;11623 B07872.110;14081 B07872.111;14408 B07872.112;13224 B07872.113;14547 B07872.199;1\
    4918 B07872.115;15270 B07872.116;14932 B07872.117;15277 B07872.200;15538 B07872.119;15715 B078\
    72.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03301 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-873861) 67108864, degreeTerms% "03301 1;03304 -\
    1;08940 -1;10737 -1;10764 -1;11616 -1;13400 -1;14063 -1;14081 -1;14408 -1;13878 -1;14891 -1;14\
    918 -1;15270 -1;15433 -1;15526 -1;15538 -1;15715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03304 B07872.104;08940 B07872.130;10737 B07872.122;10764 B07872.107;11616 B07872.108;13400 B07\
    872.131;14063 B07872.124;14081 B07872.111;14408 B07872.112;13878 B07872.132;14891 B07872.126;1\
    4918 B07872.115;15270 B07872.116;15433 B07872.133;15526 B07872.128;15538 B07872.119;15715 B078\
    72.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03301 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-368963) 67108864, degreeTerms% "03301 1;03303 -\
    1;09039 -1;10744 -1;10771 -1;11623 -1;13400 -1;14063 -1;14081 -1;14408 -1;14035 -1;14912 -1;14\
    932 -1;15277 -1;15433 -1;15526 -1;15538 -1;15715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03303 B07872.104;09039 B07872.201;10744 B07872.123;10771 B07872.109;11623 B07872.110;13400 B07\
    872.131;14063 B07872.124;14081 B07872.111;14408 B07872.112;14035 B07872.135;14912 B07872.127;1\
    4932 B07872.117;15277 B07872.200;15433 B07872.133;15526 B07872.128;15538 B07872.119;15715 B078\
    72.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03301 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-288491) 67108864, degreeTerms% "03301 1;03302 -\
    1;12094 -1;13201 -1;13224 -1;14547 -1;13878 -1;14891 -1;14918 -1;15270 -1;14035 -1;14912 -1;14\
    932 -1;15277 -1;15433 -1;15526 -1;15538 -1;15715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03302 B07872.104;12094 B07872.134;13201 B07872.125;13224 B07872.113;14547 B07872.199;13878 B07\
    872.132;14891 B07872.126;14918 B07872.115;15270 B07872.116;14035 B07872.135;14912 B07872.127;1\
    4932 B07872.117;15277 B07872.200;15433 B07872.133;15526 B07872.128;15538 B07872.119;15715 B078\
    72.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (100851) 67108864, degreeTerms% "06817 1;0682\
    3 -1;16642 -1;17419 -1;18792 -1;19845 -1;18793 -1;19846 -1;23119 -1;23449 -1;22445 -1;2443\
    2 -1;26383 -1;27240 -1;26386 -1;27241 -1;30712 -1;31248 -1;25272 -1;25530 -1;28843 -1;2957\
    1 -1;28844 -1;29572 -1;31594 -1;31992 -1;32477 -1;33028 -1;33754 -1;34301 -1;33755 -1;3430\
    2 -1;34533 -1;34644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06823 B07872.121;16642 B07872.136;17419 B07872.137;18792 B07872.138;19845 B07872.139;18793 B07\
    872.140;19846 B07872.141;23119 B07872.142;23449 B07872.143;22445 B07872.144;24432 B07872.202;2\
    6383 B07872.146;27240 B07872.147;26386 B07872.148;27241 B07872.203;30712 B07872.150;31248 B078\
    72.151;25272 B07872.152;25530 B07872.153;28843 B07872.154;29571 B07872.155;28844 B07872.156;29\
    572 B07872.157;31594 B07872.158;31992 B07872.159;32477 B07872.160;33028 B07872.161;33754 B0787\
    2.162;34301 B07872.163;33755 B07872.164;34302 B07872.165;34533 B07872.166;34644 B07872.167"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-669489) 67108864, degreeTerms% "06817 1;06822 -\
    1;17255 -1;17419 -1;19661 -1;19845 -1;19662 -1;19846 -1;23371 -1;23449 -1;24366 -1;24432 -1;27\
    119 -1;27240 -1;27121 -1;27241 -1;31186 -1;31248 -1;25452 -1;25530 -1;29414 -1;29571 -1;29415 \
    -1;29572 -1;31930 -1;31992 -1;32959 -1;33028 -1;34196 -1;34301 -1;34197 -1;34302 -1;34594 -1;3\
    4644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06822 B07872.121;17255 B07872.168;17419 B07872.137;19661 B07872.169;19845 B07872.139;19662 B07\
    872.170;19846 B07872.141;23371 B07872.171;23449 B07872.143;24366 B07872.172;24432 B07872.202;2\
    7119 B07872.173;27240 B07872.147;27121 B07872.174;27241 B07872.203;31186 B07872.175;31248 B078\
    72.151;25452 B07872.176;25530 B07872.153;29414 B07872.177;29571 B07872.155;29415 B07872.178;29\
    572 B07872.157;31930 B07872.179;31992 B07872.159;32959 B07872.180;33028 B07872.161;34196 B0787\
    2.181;34301 B07872.163;34197 B07872.182;34302 B07872.165;34594 B07872.183;34644 B07872.167"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-717009) 33554432, degreeTerms% "06817 1;06821 -\
    1;18558 -1;18792 -1;19661 -1;19845 -1;22844 -1;23119 -1;23371 -1;23449 -1;26217 -1;26383 -1;27\
    119 -1;27240 -1;30660 -1;30712 -1;31186 -1;31248 -1;28710 -1;28843 -1;29414 -1;29571 -1;31542 \
    -1;31594 -1;31930 -1;31992 -1;33663 -1;33754 -1;34196 -1;34301 -1;34461 -1;34533 -1;34594 -1;3\
    4644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06821 B07872.121;18558 B07872.185;18792 B07872.138;19661 B07872.169;19845 B07872.139;22844 B07\
    872.186;23119 B07872.142;23371 B07872.171;23449 B07872.143;26217 B07872.187;26383 B07872.146;2\
    7119 B07872.173;27240 B07872.147;30660 B07872.188;30712 B07872.150;31186 B07872.175;31248 B078\
    72.151;28710 B07872.189;28843 B07872.154;29414 B07872.177;29571 B07872.155;31542 B07872.190;31\
    594 B07872.158;31930 B07872.179;31992 B07872.159;33663 B07872.191;33754 B07872.162;34196 B0787\
    2.181;34301 B07872.163;34461 B07872.192;34533 B07872.166;34594 B07872.183;34644 B07872.167"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (440043) 67108864, degreeTerms% "06817 1;0682\
    0 -1;18568 -1;18793 -1;19662 -1;19846 -1;22844 -1;23119 -1;23371 -1;23449 -1;26229 -1;2638\
    6 -1;27121 -1;27241 -1;30660 -1;30712 -1;31186 -1;31248 -1;28711 -1;28844 -1;29415 -1;2957\
    2 -1;31542 -1;31594 -1;31930 -1;31992 -1;33664 -1;33755 -1;34197 -1;34302 -1;34461 -1;3453\
    3 -1;34594 -1;34644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06820 B07872.121;18568 B07872.204;18793 B07872.140;19662 B07872.170;19846 B07872.141;22844 B07\
    872.186;23119 B07872.142;23371 B07872.171;23449 B07872.143;26229 B07872.194;26386 B07872.148;2\
    7121 B07872.174;27241 B07872.203;30660 B07872.188;30712 B07872.150;31186 B07872.175;31248 B078\
    72.151;28711 B07872.198;28844 B07872.156;29415 B07872.178;29572 B07872.157;31542 B07872.190;31\
    594 B07872.158;31930 B07872.179;31992 B07872.159;33664 B07872.196;33755 B07872.164;34197 B0787\
    2.182;34302 B07872.165;34461 B07872.192;34533 B07872.166;34594 B07872.183;34644 B07872.167"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-126801) 16777216, degreeTerms% "06817 1;06\
    819 -1;21998 -1;22445 -1;24366 -1;24432 -1;26217 -1;26383 -1;27119 -1;27240 -1;26229 -1;26\
    386 -1;27121 -1;27241 -1;30660 -1;30712 -1;31186 -1;31248 -1;32419 -1;32477 -1;32959 -1;33\
    028 -1;33663 -1;33754 -1;34196 -1;34301 -1;33664 -1;33755 -1;34197 -1;34302 -1;34461 -1;34\
    533 -1;34594 -1;34644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06819 B07872.121;21998 B07872.193;22445 B07872.144;24366 B07872.172;24432 B07872.202;26217 B07\
    872.187;26383 B07872.146;27119 B07872.173;27240 B07872.147;26229 B07872.194;26386 B07872.148;2\
    7121 B07872.174;27241 B07872.203;30660 B07872.188;30712 B07872.150;31186 B07872.175;31248 B078\
    72.151;32419 B07872.195;32477 B07872.160;32959 B07872.180;33028 B07872.161;33663 B07872.191;33\
    754 B07872.162;34196 B07872.181;34301 B07872.163;33664 B07872.196;33755 B07872.164;34197 B0787\
    2.182;34302 B07872.165;34461 B07872.192;34533 B07872.166;34594 B07872.183;34644 B07872.167"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1081683) 67108864, degreeTerms% "06817 1;0\
    6818 -1;25088 -1;25272 -1;25452 -1;25530 -1;28710 -1;28843 -1;29414 -1;29571 -1;28711 -1;2\
    8844 -1;29415 -1;29572 -1;31542 -1;31594 -1;31930 -1;31992 -1;32419 -1;32477 -1;32959 -1;3\
    3028 -1;33663 -1;33754 -1;34196 -1;34301 -1;33664 -1;33755 -1;34197 -1;34302 -1;34461 -1;3\
    4533 -1;34594 -1;34644 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06818 B07872.121;25088 B07872.197;25272 B07872.152;25452 B07872.176;25530 B07872.153;28710 B07\
    872.189;28843 B07872.154;29414 B07872.177;29571 B07872.155;28711 B07872.198;28844 B07872.156;2\
    9415 B07872.178;29572 B07872.157;31542 B07872.190;31594 B07872.158;31930 B07872.179;31992 B078\
    72.159;32419 B07872.195;32477 B07872.160;32959 B07872.180;33028 B07872.161;33663 B07872.191;33\
    754 B07872.162;34196 B07872.181;34301 B07872.163;33664 B07872.196;33755 B07872.164;34197 B0787\
    2.182;34302 B07872.165;34461 B07872.192;34533 B07872.166;34594 B07872.183;34644 B07872.167"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03318 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-432777) 33554432, degreeTerms% "03318 1;03322 \
    -1;06829 -1;08152 -1;10758 -2;11629 -2;14075 -1;14413 -1;13150 -1;14547 -1;14905 -2;15277 -2;1\
    5532 -1;15721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03322 B07872.104;06829 B07872.121;08152 B07872.106;10758 B07872.122;11629 B07872.108;10758 B07\
    872.123;11629 B07872.110;14075 B07872.124;14413 B07872.112;13150 B07872.125;14547 B07872.114;1\
    4905 B07872.126;15277 B07872.116;14905 B07872.127;15277 B07872.118;15532 B07872.128;15721 B078\
    72.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03318 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-189653) 67108864, degreeTerms% "03318 1;03321 \
    -1;06847 -1;08152 -1;10778 -2;11629 -2;14087 -1;14413 -1;13211 -1;14547 -1;14925 -2;15277 -2;1\
    5544 -1;15721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03321 B07872.104;06847 B07872.105;08152 B07872.106;10778 B07872.107;11629 B07872.108;10778 B07\
    872.109;11629 B07872.110;14087 B07872.111;14413 B07872.112;13211 B07872.113;14547 B07872.114;1\
    4925 B07872.115;15277 B07872.116;14925 B07872.117;15277 B07872.118;15544 B07872.119;15721 B078\
    72.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03318 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-28819) 4194304, degreeTerms% "03318 1;0332\
    0 -1;09046 -1;10758 -1;10778 -1;11629 -1;13406 -1;14075 -1;14087 -1;14413 -1;13989 -1;1490\
    5 -1;14925 -1;15277 -1;15439 -1;15532 -1;15544 -1;15721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03320 B07872.129;09046 B07872.130;10758 B07872.122;10778 B07872.107;11629 B07872.108;13406 B07\
    872.131;14075 B07872.124;14087 B07872.111;14413 B07872.112;13989 B07872.132;14905 B07872.126;1\
    4925 B07872.115;15277 B07872.116;15439 B07872.133;15532 B07872.128;15544 B07872.119;15721 B078\
    72.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-28819) 4194304, degreeTerms% "03318 1;0332\
    0 -1;09046 -1;10758 -1;10778 -1;11629 -1;13406 -1;14075 -1;14087 -1;14413 -1;13989 -1;1490\
    5 -1;14925 -1;15277 -1;15439 -1;15532 -1;15544 -1;15721 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows07920
end
end
