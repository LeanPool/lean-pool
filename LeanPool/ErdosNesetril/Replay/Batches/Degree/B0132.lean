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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows08256
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P038

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/


@[expose] public section

/- ENReplay.Batches.Degree.B0132 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08448


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01637 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-610131) 67108864, degreeTerms% "01637 1;01647 -\
    1;04303 -1;04431 -1;07668 -1;07971 -1;06558 -1;06948 -1;10553 -1;10846 -1;06572 -1;06955 -1;10\
    560 -1;10853 -1;09285 -1;09450 -1;11589 -1;11744 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01647 B08448.0;04303 B08448.1;04431 B08448.2;06558 B08448.3;06948 B08448.4;06572 B08448.5;0695\
    5 B08448.6;09285 B08448.7;09450 B08448.8;07668 B08448.9;07971 B08448.10;10553 B08448.11;10846 \
    B08448.12;10560 B08448.13;10853 B08448.14;11589 B08448.15;11744 B08448.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01637 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1445061) 16777216, degreeTerms% "01637 1;01638 \
    -1;07146 -1;07347 -1;07668 -1;07971 -1;09920 -1;10152 -1;10553 -1;10846 -1;09927 -1;10159 -1;1\
    0560 -1;10853 -1;11190 -1;11415 -1;11589 -1;11744 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01638 B08448.0;07146 B08448.17;07347 B08448.18;07668 B08448.9;07971 B08448.10;09920 B08448.19;\
    10152 B08448.20;10553 B08448.11;10846 B08448.12;09927 B08448.21;10159 B08448.22;10560 B08448.1\
    3;10853 B08448.14;11190 B08448.23;11415 B08448.24;11589 B08448.15;11744 B08448.16"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01637 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (407297) 67108864, degreeTerms% "01637 1;0164\
    3 -1;05347 -1;05786 -1;06558 -1;06948 -1;09920 -1;10152 -1;10553 -1;10846 -1;08425 -1;0851\
    9 -1;09285 -1;09450 -1;11190 -1;11415 -1;11589 -1;11744 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01643 B08448.0;05347 B08448.25;05786 B08448.26;06558 B08448.3;06948 B08448.4;08425 B08448.27;0\
    8519 B08448.28;09285 B08448.7;09450 B08448.8;09920 B08448.19;10152 B08448.20;10553 B08448.11;1\
    0846 B08448.12;11190 B08448.23;11415 B08448.24;11589 B08448.15;11744 B08448.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01637 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-45735) 1048576, degreeTerms% "01637 1;01640 -1;\
    05361 -1;05791 -1;06572 -1;06955 -1;09927 -1;10159 -1;10560 -1;10853 -1;08425 -1;08519 -1;0928\
    5 -1;09450 -1;11190 -1;11415 -1;11589 -1;11744 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01640 B08448.0;05361 B08448.29;05791 B08448.30;06572 B08448.5;06955 B08448.6;08425 B08448.27;0\
    8519 B08448.28;09285 B08448.7;09450 B08448.8;09927 B08448.21;10159 B08448.22;10560 B08448.13;1\
    0853 B08448.14;11190 B08448.23;11415 B08448.24;11589 B08448.15;11744 B08448.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3076163) 67108864, degreeTerms% "07142 1;07\
    148 -1;16800 -1;17472 -1;19410 -1;20076 -1;19912 -1;20254 -1;23556 -1;23748 -1;24527 -1;25\
    097 -1;26549 -1;28206 -1;27664 -1;28742 -1;32289 -1;32801 -1;24528 -1;25098 -1;26550 -1;28\
    207 -1;27665 -1;28743 -1;32290 -1;32802 -1;34693 -1;34761 -1;34882 -1;35181 -1;34980 -1;35\
    237 -1;35332 -1;35444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07148 B08448.31;16800 B08448.32;17472 B08448.33;19410 B08448.34;20076 B08448.35;19912 B08448.3\
    6;20254 B08448.37;23556 B08448.38;23748 B08448.39;24527 B08448.40;25097 B08448.41;26549 B08448\
    .42;28206 B08448.43;27664 B08448.44;28742 B08448.45;32289 B08448.46;32801 B08448.47;24528 B084\
    48.48;25098 B08448.49;26550 B08448.50;28207 B08448.51;27665 B08448.52;28743 B08448.53;32290 B0\
    8448.54;32802 B08448.55;34693 B08448.56;34761 B08448.57;34882 B08448.58;35181 B08448.59;34980 \
    B08448.60;35237 B08448.61;35332 B08448.62;35444 B08448.63"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-841735) 67108864, degreeTerms% "07142 1;07147 -\
    1;17041 -1;17472 -1;19439 -1;20076 -1;20124 -1;20254 -1;23674 -1;23748 -1;24723 -1;25097 -1;26\
    601 -1;28206 -1;28500 -1;28742 -1;32657 -1;32801 -1;24736 -1;25098 -1;26603 -1;28207 -1;28501 \
    -1;28743 -1;32658 -1;32802 -1;34726 -1;34761 -1;35150 -1;35181 -1;35206 -1;35237 -1;35383 -1;3\
    5444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07147 B08448.31;17041 B08448.64;17472 B08448.33;19439 B08448.65;20076 B08448.35;20124 B08448.6\
    6;20254 B08448.37;23674 B08448.67;23748 B08448.39;24723 B08448.68;25097 B08448.41;26601 B08448\
    .69;28206 B08448.43;28500 B08448.70;28742 B08448.45;32657 B08448.71;32801 B08448.47;24736 B084\
    48.72;25098 B08448.49;26603 B08448.73;28207 B08448.51;28501 B08448.74;28743 B08448.53;32658 B0\
    8448.75;32802 B08448.55;34726 B08448.76;34761 B08448.57;35150 B08448.77;35181 B08448.59;35206 \
    B08448.78;35237 B08448.61;35383 B08448.79;35444 B08448.63"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (340277) 33554432, degreeTerms% "07142 1;0714\
    6 -1;17736 -1;19410 -1;19439 -1;20076 -1;23509 -1;23556 -1;23674 -1;23748 -1;22713 -1;2654\
    9 -1;26601 -1;28206 -1;32168 -1;32289 -1;32657 -1;32801 -1;22717 -1;26550 -1;26603 -1;2820\
    7 -1;32169 -1;32290 -1;32658 -1;32802 -1;30489 -1;34882 -1;35150 -1;35181 -1;35281 -1;3533\
    2 -1;35383 -1;35444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07146 B08448.31;17736 B08448.80;19410 B08448.34;19439 B08448.65;20076 B08448.35;23509 B08448.8\
    1;23556 B08448.38;23674 B08448.67;23748 B08448.39;22713 B08448.82;26549 B08448.42;26601 B08448\
    .69;28206 B08448.43;32168 B08448.83;32289 B08448.46;32657 B08448.71;32801 B08448.47;22717 B084\
    48.84;26550 B08448.50;26603 B08448.73;28207 B08448.51;32169 B08448.85;32290 B08448.54;32658 B0\
    8448.75;32802 B08448.55;30489 B08448.86;34882 B08448.58;35150 B08448.77;35181 B08448.59;35281 \
    B08448.87;35332 B08448.62;35383 B08448.79;35444 B08448.63"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (798925) 67108864, degreeTerms% "07142 1;0714\
    5 -1;19401 -1;19912 -1;20124 -1;20254 -1;23509 -1;23556 -1;23674 -1;23748 -1;27537 -1;2766\
    4 -1;28500 -1;28742 -1;32168 -1;32289 -1;32657 -1;32801 -1;27538 -1;27665 -1;28501 -1;2874\
    3 -1;32169 -1;32290 -1;32658 -1;32802 -1;34938 -1;34980 -1;35206 -1;35237 -1;35281 -1;3533\
    2 -1;35383 -1;35444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07145 B08448.31;19401 B08448.88;19912 B08448.36;20124 B08448.66;20254 B08448.37;23509 B08448.8\
    1;23556 B08448.38;23674 B08448.67;23748 B08448.39;27537 B08448.89;27664 B08448.44;28500 B08448\
    .70;28742 B08448.45;32168 B08448.83;32289 B08448.46;32657 B08448.71;32801 B08448.47;27538 B084\
    48.90;27665 B08448.52;28501 B08448.74;28743 B08448.53;32169 B08448.85;32290 B08448.54;32658 B0\
    8448.75;32802 B08448.55;34938 B08448.91;34980 B08448.60;35206 B08448.78;35237 B08448.61;35281 \
    B08448.87;35332 B08448.62;35383 B08448.79;35444 B08448.63"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (961987) 33554432, degreeTerms% "07142 1;0714\
    4 -1;21832 -1;24527 -1;24723 -1;25097 -1;22713 -1;26549 -1;26601 -1;28206 -1;27537 -1;2766\
    4 -1;28500 -1;28742 -1;32168 -1;32289 -1;32657 -1;32801 -1;28087 -1;34693 -1;34726 -1;3476\
    1 -1;30489 -1;34882 -1;35150 -1;35181 -1;34938 -1;34980 -1;35206 -1;35237 -1;35281 -1;3533\
    2 -1;35383 -1;35444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07144 B08448.31;21832 B08448.92;24527 B08448.40;24723 B08448.68;25097 B08448.41;22713 B08448.8\
    2;26549 B08448.42;26601 B08448.69;28206 B08448.43;27537 B08448.89;27664 B08448.44;28500 B08448\
    .70;28742 B08448.45;32168 B08448.83;32289 B08448.46;32657 B08448.71;32801 B08448.47;28087 B084\
    48.93;34693 B08448.56;34726 B08448.76;34761 B08448.57;30489 B08448.86;34882 B08448.58;35150 B0\
    8448.77;35181 B08448.59;34938 B08448.91;34980 B08448.60;35206 B08448.78;35237 B08448.61;35281 \
    B08448.87;35332 B08448.62;35383 B08448.79;35444 B08448.63"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (789857) 33554432, degreeTerms% "07142 1;0714\
    3 -1;21847 -1;24528 -1;24736 -1;25098 -1;22717 -1;26550 -1;26603 -1;28207 -1;27538 -1;2766\
    5 -1;28501 -1;28743 -1;32169 -1;32290 -1;32658 -1;32802 -1;28087 -1;34693 -1;34726 -1;3476\
    1 -1;30489 -1;34882 -1;35150 -1;35181 -1;34938 -1;34980 -1;35206 -1;35237 -1;35281 -1;3533\
    2 -1;35383 -1;35444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07143 B08448.31;21847 B08448.94;24528 B08448.48;24736 B08448.72;25098 B08448.49;22717 B08448.8\
    4;26550 B08448.50;26603 B08448.73;28207 B08448.51;27538 B08448.90;27665 B08448.52;28501 B08448\
    .74;28743 B08448.53;32169 B08448.85;32290 B08448.54;32658 B08448.75;32802 B08448.55;28087 B084\
    48.93;34693 B08448.56;34726 B08448.76;34761 B08448.57;30489 B08448.86;34882 B08448.58;35150 B0\
    8448.77;35181 B08448.59;34938 B08448.91;34980 B08448.60;35206 B08448.78;35237 B08448.61;35281 \
    B08448.87;35332 B08448.62;35383 B08448.79;35444 B08448.63"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07149 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-68077) 4194304, degreeTerms% "07149 1;0715\
    4 -1;16801 -1;17473 -1;19406 -1;20078 -1;19913 -1;20256 -1;23558 -1;23751 -1;24529 -2;2509\
    9 -2;26544 -2;28209 -2;27667 -2;28745 -2;32294 -2;32806 -2;34694 -1;34762 -1;34883 -1;3518\
    2 -1;34981 -1;35238 -1;35333 -1;35445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07154 B08448.31;16801 B08448.32;17473 B08448.33;19406 B08448.34;20078 B08448.35;19913 B08448.3\
    6;20256 B08448.37;23558 B08448.38;23751 B08448.39;24529 B08448.40;25099 B08448.41;26544 B08448\
    .42;28209 B08448.43;27667 B08448.44;28745 B08448.45;32294 B08448.46;32806 B08448.47;24529 B084\
    48.48;25099 B08448.49;26544 B08448.50;28209 B08448.51;27667 B08448.52;28745 B08448.53;32294 B0\
    8448.54;32806 B08448.55;34694 B08448.56;34762 B08448.57;34883 B08448.58;35182 B08448.59;34981 \
    B08448.60;35238 B08448.61;35333 B08448.62;35445 B08448.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07149 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (128575) 67108864, degreeTerms% "07149 1;07153 -\
    1;17051 -1;17473 -1;19437 -1;20078 -1;20126 -1;20256 -1;23677 -1;23751 -1;24744 -2;25099 -2;26\
    599 -2;28209 -2;28503 -2;28745 -2;32662 -2;32806 -2;34728 -1;34762 -1;35151 -1;35182 -1;35207 \
    -1;35238 -1;35384 -1;35445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07153 B08448.31;17051 B08448.64;17473 B08448.33;19437 B08448.65;20078 B08448.35;20126 B08448.6\
    6;20256 B08448.37;23677 B08448.67;23751 B08448.39;24744 B08448.68;25099 B08448.41;26599 B08448\
    .69;28209 B08448.43;28503 B08448.70;28745 B08448.45;32662 B08448.71;32806 B08448.47;24744 B084\
    48.72;25099 B08448.49;26599 B08448.73;28209 B08448.51;28503 B08448.74;28745 B08448.53;32662 B0\
    8448.75;32806 B08448.55;34728 B08448.76;34762 B08448.57;35151 B08448.77;35182 B08448.59;35207 \
    B08448.78;35238 B08448.61;35384 B08448.79;35445 B08448.63"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07149 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (326441) 67108864, degreeTerms% "07149 1;07152 -\
    1;17733 -1;19406 -1;19437 -1;20078 -1;23510 -1;23558 -1;23677 -1;23751 -1;22711 -2;26544 -2;26\
    599 -2;28209 -2;32173 -2;32294 -2;32662 -2;32806 -2;30487 -1;34883 -1;35151 -1;35182 -1;35282 \
    -1;35333 -1;35384 -1;35445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07152 B08448.31;17733 B08448.80;19406 B08448.34;19437 B08448.65;20078 B08448.35;23510 B08448.8\
    1;23558 B08448.38;23677 B08448.67;23751 B08448.39;22711 B08448.82;26544 B08448.42;26599 B08448\
    .69;28209 B08448.43;32173 B08448.83;32294 B08448.46;32662 B08448.71;32806 B08448.47;22711 B084\
    48.84;26544 B08448.50;26599 B08448.73;28209 B08448.51;32173 B08448.85;32294 B08448.54;32662 B0\
    8448.75;32806 B08448.55;30487 B08448.86;34883 B08448.58;35151 B08448.77;35182 B08448.59;35282 \
    B08448.87;35333 B08448.62;35384 B08448.79;35445 B08448.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07149 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3211485) 67108864, degreeTerms% "07149 1;0\
    7151 -1;19384 -1;19913 -1;20126 -1;20256 -1;23510 -1;23558 -1;23677 -1;23751 -1;27536 -2;2\
    7667 -2;28503 -2;28745 -2;32173 -2;32294 -2;32662 -2;32806 -2;34939 -1;34981 -1;35207 -1;3\
    5238 -1;35282 -1;35333 -1;35384 -1;35445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07151 B08448.31;19384 B08448.88;19913 B08448.36;20126 B08448.66;20256 B08448.37;23510 B08448.8\
    1;23558 B08448.38;23677 B08448.67;23751 B08448.39;27536 B08448.89;27667 B08448.44;28503 B08448\
    .70;28745 B08448.45;32173 B08448.83;32294 B08448.46;32662 B08448.71;32806 B08448.47;27536 B084\
    48.90;27667 B08448.52;28503 B08448.74;28745 B08448.53;32173 B08448.85;32294 B08448.54;32662 B0\
    8448.75;32806 B08448.55;34939 B08448.91;34981 B08448.60;35207 B08448.78;35238 B08448.61;35282 \
    B08448.87;35333 B08448.62;35384 B08448.79;35445 B08448.63"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07149 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2471047) 67108864, degreeTerms% "07149 1;0\
    7150 -1;21844 -1;24529 -1;24744 -1;25099 -1;22711 -1;26544 -1;26599 -1;28209 -1;27536 -1;2\
    7667 -1;28503 -1;28745 -1;32173 -1;32294 -1;32662 -1;32806 -1;28096 -1;34694 -1;34728 -1;3\
    4762 -1;30487 -1;34883 -1;35151 -1;35182 -1;34939 -1;34981 -1;35207 -1;35238 -1;35282 -1;3\
    5333 -1;35384 -1;35445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07150 B08448.95;21844 B08448.92;24529 B08448.40;24744 B08448.68;25099 B08448.41;22711 B08448.8\
    2;26544 B08448.42;26599 B08448.69;28209 B08448.43;27536 B08448.89;27667 B08448.44;28503 B08448\
    .70;28745 B08448.45;32173 B08448.83;32294 B08448.46;32662 B08448.71;32806 B08448.47;28096 B084\
    48.93;34694 B08448.56;34728 B08448.76;34762 B08448.57;30487 B08448.86;34883 B08448.58;35151 B0\
    8448.77;35182 B08448.59;34939 B08448.91;34981 B08448.60;35207 B08448.78;35238 B08448.61;35282 \
    B08448.87;35333 B08448.62;35384 B08448.79;35445 B08448.63"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2471047) 67108864, degreeTerms% "07149 1;0\
    7150 -1;21844 -1;24529 -1;24744 -1;25099 -1;22711 -1;26544 -1;26599 -1;28209 -1;27536 -1;2\
    7667 -1;28503 -1;28745 -1;32173 -1;32294 -1;32662 -1;32806 -1;28096 -1;34694 -1;34728 -1;3\
    4762 -1;30487 -1;34883 -1;35151 -1;35182 -1;34939 -1;34981 -1;35207 -1;35238 -1;35282 -1;3\
    5333 -1;35384 -1;35445 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08464


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3054623) 67108864, degreeTerms% "00595 1;00605 \
    -1;01535 -1;01786 -1;02800 -1;03350 -1;02939 -1;03475 -1;03531 -1;03713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00605 B08448.96;01535 B08448.0;01786 B08448.97;02800 B08448.98;03350 B08448.99;02939 B08448.10\
    0;03475 B08448.101;03531 B08448.102;03713 B08448.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1475069) 67108864, degreeTerms% "00595 1;00601 \
    -1;01667 -1;01786 -1;03025 -1;03350 -1;03065 -1;03475 -1;03606 -1;03713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00601 B08448.96;01667 B08448.104;01786 B08448.97;03025 B08448.105;03350 B08448.99;03065 B08448\
    .106;03475 B08448.101;03606 B08448.107;03713 B08448.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1248037) 33554432, degreeTerms% "00595 1;00598 \
    -1;02038 -1;02800 -1;03025 -1;03350 -1;03095 -1;03531 -1;03606 -1;03713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00598 B08448.96;02038 B08448.108;02800 B08448.98;03025 B08448.105;03350 B08448.99;03095 B08448\
    .109;03531 B08448.102;03606 B08448.107;03713 B08448.103"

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

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-395851) 16777216, degreeTerms% "00595 1;00596 -\
    1;02249 -1;02939 -1;03065 -1;03475 -1;03095 -1;03531 -1;03606 -1;03713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00596 B08448.96;02249 B08448.110;02939 B08448.100;03065 B08448.106;03475 B08448.101;03095 B084\
    48.109;03531 B08448.102;03606 B08448.107;03713 B08448.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01521 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1060177) 67108864, degreeTerms% "01521 1;01536 -\
    1;04151 -1;04395 -1;07359 -1;07984 -1;05687 -1;06856 -1;10113 -1;10795 -1;05741 -1;06911 -1;10\
    139 -1;10826 -1;08479 -1;09403 -1;11341 -1;11681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01536 B08448.0;04151 B08448.111;04395 B08448.2;05687 B08448.112;06856 B08448.4;05741 B08448.11\
    3;06911 B08448.6;08479 B08448.28;09403 B08448.8;07359 B08448.114;07984 B08448.10;10113 B08448.\
    115;10795 B08448.116;10139 B08448.117;10826 B08448.118;11341 B08448.24;11681 B08448.16"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01521 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1054465) 67108864, degreeTerms% "01521 1;01531 \
    -1;04273 -1;04395 -1;07681 -1;07984 -1;06460 -1;06856 -1;10476 -1;10795 -1;06509 -1;06911 -1;1\
    0581 -1;10826 -1;09218 -1;09403 -1;11526 -1;11681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01531 B08448.0;04273 B08448.119;04395 B08448.2;06460 B08448.3;06856 B08448.4;06509 B08448.5;06\
    911 B08448.6;09218 B08448.7;09403 B08448.8;07681 B08448.9;07984 B08448.10;10476 B08448.11;1079\
    5 B08448.116;10581 B08448.13;10826 B08448.118;11526 B08448.15;11681 B08448.16"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01521 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-512867) 67108864, degreeTerms% "01521 1;01522 -\
    1;07159 -1;07359 -1;07681 -1;07984 -1;09857 -1;10113 -1;10476 -1;10795 -1;09948 -1;10139 -1;10\
    581 -1;10826 -1;11116 -1;11341 -1;11526 -1;11681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01522 B08448.0;07159 B08448.17;07359 B08448.114;07681 B08448.9;07984 B08448.10;09857 B084\
      48.19;10113 B08448.115;10476 B08448.11;10795 B08448.116;09948 B08448.21;10139 B08448.117\
      \x3b10581 B08448.13;10826 B08448.118;11116 B08448.23;11341 B08448.24;11526 B08448.15;116\
      81 B08448.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01521 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-137439) 67108864, degreeTerms% "01521 1;01527 -\
    1;05214 -1;05687 -1;06460 -1;06856 -1;09857 -1;10113 -1;10476 -1;10795 -1;08338 -1;08479 -1;09\
    218 -1;09403 -1;11116 -1;11341 -1;11526 -1;11681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01527 B08448.0;05214 B08448.25;05687 B08448.112;06460 B08448.3;06856 B08448.4;08338 B0844\
      8.27;08479 B08448.28;09218 B08448.7;09403 B08448.8;09857 B08448.19;10113 B08448.115;1047\
      6 B08448.11;10795 B08448.116;11116 B08448.23;11341 B08448.24;11526 B08448.15;11681 B0844\
      8.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01521 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-711379) 33554432, degreeTerms% "01521 1;01524 -\
    1;05305 -1;05741 -1;06509 -1;06911 -1;09948 -1;10139 -1;10581 -1;10826 -1;08338 -1;08479 -1;09\
    218 -1;09403 -1;11116 -1;11341 -1;11526 -1;11681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01524 B08448.0;05305 B08448.29;05741 B08448.113;06509 B08448.5;06911 B08448.6;08338 B0844\
      8.27;08479 B08448.28;09218 B08448.7;09403 B08448.8;09948 B08448.21;10139 B08448.117;1058\
      1 B08448.13;10826 B08448.118;11116 B08448.23;11341 B08448.24;11526 B08448.15;11681 B0844\
      8.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-591213) 67108864, degreeTerms% "07155 1;07161 -\
    1;16802 -1;17474 -1;19426 -1;20085 -1;19915 -1;20257 -1;23560 -1;23752 -1;24516 -1;25101 -1;26\
    576 -1;28220 -1;27654 -1;28730 -1;32295 -1;32807 -1;24530 -1;25109 -1;26587 -1;28228 -1;27669 \
    -1;28747 -1;32303 -1;32816 -1;34685 -1;34763 -1;34884 -1;35183 -1;34982 -1;35239 -1;35334 -1;3\
    5446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07161 B08448.31;16802 B08448.32;17474 B08448.33;19426 B08448.34;20085 B08448.35;19915 B08448.3\
    6;20257 B08448.37;23560 B08448.38;23752 B08448.39;24516 B08448.120;25101 B08448.41;26576 B0844\
    8.42;28220 B08448.43;27654 B08448.44;28730 B08448.45;32295 B08448.46;32807 B08448.47;24530 B08\
    448.121;25109 B08448.49;26587 B08448.50;28228 B08448.51;27669 B08448.52;28747 B08448.53;32303 \
    B08448.54;32816 B08448.55;34685 B08448.56;34763 B08448.57;34884 B08448.58;35183 B08448.59;3498\
    2 B08448.60;35239 B08448.61;35334 B08448.62;35446 B08448.63"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-194203) 33554432, degreeTerms% "07155 1;07\
    160 -1;17052 -1;17474 -1;19464 -1;20085 -1;20127 -1;20257 -1;23678 -1;23752 -1;24746 -1;25\
    101 -1;26646 -1;28220 -1;28488 -1;28730 -1;32663 -1;32807 -1;24750 -1;25109 -1;26649 -1;28\
    228 -1;28505 -1;28747 -1;32672 -1;32816 -1;34729 -1;34763 -1;35152 -1;35183 -1;35208 -1;35\
    239 -1;35385 -1;35446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07160 B08448.31;17052 B08448.64;17474 B08448.33;19464 B08448.65;20085 B08448.35;20127 B08448.6\
    6;20257 B08448.37;23678 B08448.67;23752 B08448.39;24746 B08448.68;25101 B08448.41;26646 B08448\
    .69;28220 B08448.43;28488 B08448.70;28730 B08448.45;32663 B08448.71;32807 B08448.47;24750 B084\
    48.72;25109 B08448.49;26649 B08448.73;28228 B08448.51;28505 B08448.74;28747 B08448.53;32672 B0\
    8448.75;32816 B08448.55;34729 B08448.76;34763 B08448.57;35152 B08448.77;35183 B08448.59;35208 \
    B08448.78;35239 B08448.61;35385 B08448.79;35446 B08448.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-650187) 67108864, degreeTerms% "07155 1;07\
    159 -1;17745 -1;19426 -1;19464 -1;20085 -1;23512 -1;23560 -1;23678 -1;23752 -1;22733 -1;26\
    576 -1;26646 -1;28220 -1;32174 -1;32295 -1;32663 -1;32807 -1;22751 -1;26587 -1;26649 -1;28\
    228 -1;32182 -1;32303 -1;32672 -1;32816 -1;30503 -1;34884 -1;35152 -1;35183 -1;35283 -1;35\
    334 -1;35385 -1;35446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07159 B08448.31;17745 B08448.80;19426 B08448.34;19464 B08448.65;20085 B08448.35;23512 B08448.8\
    1;23560 B08448.38;23678 B08448.67;23752 B08448.39;22733 B08448.82;26576 B08448.42;26646 B08448\
    .69;28220 B08448.43;32174 B08448.83;32295 B08448.46;32663 B08448.71;32807 B08448.47;22751 B084\
    48.84;26587 B08448.50;26649 B08448.73;28228 B08448.51;32182 B08448.85;32303 B08448.54;32672 B0\
    8448.75;32816 B08448.55;30503 B08448.86;34884 B08448.58;35152 B08448.77;35183 B08448.59;35283 \
    B08448.87;35334 B08448.62;35385 B08448.79;35446 B08448.63"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-549939) 16777216, degreeTerms% "07155 1;07\
    158 -1;19395 -1;19915 -1;20127 -1;20257 -1;23512 -1;23560 -1;23678 -1;23752 -1;27519 -1;27\
    654 -1;28488 -1;28730 -1;32174 -1;32295 -1;32663 -1;32807 -1;27527 -1;27669 -1;28505 -1;28\
    747 -1;32182 -1;32303 -1;32672 -1;32816 -1;34940 -1;34982 -1;35208 -1;35239 -1;35283 -1;35\
    334 -1;35385 -1;35446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07158 B08448.31;19395 B08448.88;19915 B08448.36;20127 B08448.66;20257 B08448.37;23512 B08448.8\
    1;23560 B08448.38;23678 B08448.67;23752 B08448.39;27519 B08448.89;27654 B08448.44;28488 B08448\
    .70;28730 B08448.45;32174 B08448.83;32295 B08448.46;32663 B08448.71;32807 B08448.47;27527 B084\
    48.90;27669 B08448.52;28505 B08448.74;28747 B08448.53;32182 B08448.85;32303 B08448.54;32672 B0\
    8448.75;32816 B08448.55;34940 B08448.91;34982 B08448.60;35208 B08448.78;35239 B08448.61;35283 \
    B08448.87;35334 B08448.62;35385 B08448.79;35446 B08448.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (148457) 33554432, degreeTerms% "07155 1;07157 -\
    1;21822 -1;24516 -1;24746 -1;25101 -1;22733 -1;26576 -1;26646 -1;28220 -1;27519 -1;27654 -1;28\
    488 -1;28730 -1;32174 -1;32295 -1;32663 -1;32807 -1;28074 -1;34685 -1;34729 -1;34763 -1;30503 \
    -1;34884 -1;35152 -1;35183 -1;34940 -1;34982 -1;35208 -1;35239 -1;35283 -1;35334 -1;35385 -1;3\
    5446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07157 B08448.31;21822 B08448.92;24516 B08448.120;24746 B08448.68;25101 B08448.41;22733 B08448.\
    82;26576 B08448.42;26646 B08448.69;28220 B08448.43;27519 B08448.89;27654 B08448.44;28488 B0844\
    8.70;28730 B08448.45;32174 B08448.83;32295 B08448.46;32663 B08448.71;32807 B08448.47;28074 B08\
    448.93;34685 B08448.56;34729 B08448.76;34763 B08448.57;30503 B08448.86;34884 B08448.58;35152 B\
    08448.77;35183 B08448.59;34940 B08448.91;34982 B08448.60;35208 B08448.78;35239 B08448.61;3528\
    3 B08448.87;35334 B08448.62;35385 B08448.79;35446 B08448.63"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (109081) 16777216, degreeTerms% "07155 1;07156 -\
    1;21855 -1;24530 -1;24750 -1;25109 -1;22751 -1;26587 -1;26649 -1;28228 -1;27527 -1;27669 -1;28\
    505 -1;28747 -1;32182 -1;32303 -1;32672 -1;32816 -1;28074 -1;34685 -1;34729 -1;34763 -1;30503 \
    -1;34884 -1;35152 -1;35183 -1;34940 -1;34982 -1;35208 -1;35239 -1;35283 -1;35334 -1;35385 -1;3\
    5446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07156 B08448.31;21855 B08448.94;24530 B08448.121;24750 B08448.72;25109 B08448.49;22751 B08448.\
    84;26587 B08448.50;26649 B08448.73;28228 B08448.51;27527 B08448.90;27669 B08448.52;28505 B0844\
    8.74;28747 B08448.53;32182 B08448.85;32303 B08448.54;32672 B08448.75;32816 B08448.55;28074 B08\
    448.93;34685 B08448.56;34729 B08448.76;34763 B08448.57;30503 B08448.86;34884 B08448.58;35152 B\
    08448.77;35183 B08448.59;34940 B08448.91;34982 B08448.60;35208 B08448.78;35239 B08448.61;3528\
    3 B08448.87;35334 B08448.62;35385 B08448.79;35446 B08448.63"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3166419) 33554432, degreeTerms% "00623 1;0063\
    0 -1;01552 -1;01802 -1;02834 -2;03387 -2;03544 -1;03726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00630 B08448.96;01552 B08448.0;01802 B08448.97;02834 B08448.98;03387 B08448.99;02834 B08448.10\
    0;03387 B08448.101;03544 B08448.102;03726 B08448.103"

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

end EN.Certificate.ReplayDegreeRows.Rows08464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08480


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2783309) 33554432, degreeTerms% "00623 1;00627 \
    -1;01685 -1;01802 -1;03044 -2;03387 -2;03623 -1;03726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00627 B08448.96;01685 B08448.104;01802 B08448.97;03044 B08448.122;03387 B08448.99;03044 B08448\
    .106;03387 B08448.101;03623 B08448.123;03726 B08448.103"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3529287) 67108864, degreeTerms% "00623 1;00624 \
    -1;02117 -1;02834 -1;03044 -1;03387 -1;03153 -1;03544 -1;03623 -1;03726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00624 B08448.124;02117 B08448.108;02834 B08448.98;03044 B08448.122;03387 B08448.99;03153 B0844\
    8.109;03544 B08448.102;03623 B08448.123;03726 B08448.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3529287) 67108864, degreeTerms% "00623 1;00624 \
    -1;02117 -1;02834 -1;03044 -1;03387 -1;03153 -1;03544 -1;03623 -1;03726 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01542 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-328061) 67108864, degreeTerms% "01542 1;01553 -\
    1;04157 -1;04401 -1;07364 -1;07990 -1;05699 -2;06869 -2;10118 -2;10800 -2;08485 -1;09409 -1;11\
    348 -1;11688 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01553 B08448.0;04157 B08448.111;04401 B08448.2;05699 B08448.112;06869 B08448.4;05699 B08448.11\
    3;06869 B08448.6;08485 B08448.28;09409 B08448.8;07364 B08448.114;07990 B08448.10;10118 B08448.\
    115;10800 B08448.116;10118 B08448.117;10800 B08448.118;11348 B08448.24;11688 B08448.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01542 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-52409) 4194304, degreeTerms% "01542 1;01549 -1;\
    04280 -1;04401 -1;07687 -1;07990 -1;06467 -2;06869 -2;10490 -2;10800 -2;09225 -1;09409 -1;1153\
    3 -1;11688 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01549 B08448.0;04280 B08448.119;04401 B08448.2;06467 B08448.3;06869 B08448.4;06467 B08448.5;06\
    869 B08448.6;09225 B08448.7;09409 B08448.8;07687 B08448.9;07990 B08448.10;10490 B08448.11;1080\
    0 B08448.116;10490 B08448.13;10800 B08448.118;11533 B08448.15;11688 B08448.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01542 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-644623) 16777216, degreeTerms% "01542 1;01543 -\
    1;07165 -1;07364 -1;07687 -1;07990 -1;09871 -2;10118 -2;10490 -2;10800 -2;11123 -1;11348 -1;11\
    533 -1;11688 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01543 B08448.0;07165 B08448.17;07364 B08448.114;07687 B08448.9;07990 B08448.10;09871 B084\
      48.19;10118 B08448.115;10490 B08448.11;10800 B08448.116;09871 B08448.21;10118 B08448.117\
      \x3b10490 B08448.13;10800 B08448.118;11123 B08448.23;11348 B08448.24;11533 B08448.15;116\
      88 B08448.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01542 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-285837) 16777216, degreeTerms% "01542 1;01545 -\
    1;05228 -1;05699 -1;06467 -1;06869 -1;09871 -1;10118 -1;10490 -1;10800 -1;08345 -1;08485 -1;09\
    225 -1;09409 -1;11123 -1;11348 -1;11533 -1;11688 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01545 B08448.125;05228 B08448.25;05699 B08448.112;06467 B08448.3;06869 B08448.4;08345 B08448.2\
    7;08485 B08448.28;09225 B08448.7;09409 B08448.8;09871 B08448.19;10118 B08448.115;10490 B08448.\
    11;10800 B08448.116;11123 B08448.23;11348 B08448.24;11533 B08448.15;11688 B08448.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-285837) 16777216, degreeTerms% "01542 1;01545 -\
    1;05228 -1;05699 -1;06467 -1;06869 -1;09871 -1;10118 -1;10490 -1;10800 -1;08345 -1;08485 -1;09\
    225 -1;09409 -1;11123 -1;11348 -1;11533 -1;11688 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07162 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-64087) 4194304, degreeTerms% "07162 1;0716\
    7 -1;16803 -1;17475 -1;19427 -1;20086 -1;19916 -1;20258 -1;23561 -1;23753 -1;24519 -2;2510\
    3 -2;26578 -2;28221 -2;27656 -2;28732 -2;32296 -2;32808 -2;34686 -1;34764 -1;34885 -1;3518\
    4 -1;34983 -1;35240 -1;35335 -1;35447 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07167 B08448.31;16803 B08448.32;17475 B08448.33;19427 B08448.34;20086 B08448.35;19916 B08448.3\
    6;20258 B08448.37;23561 B08448.38;23753 B08448.39;24519 B08448.120;25103 B08448.41;26578 B0844\
    8.42;28221 B08448.43;27656 B08448.44;28732 B08448.45;32296 B08448.46;32808 B08448.47;24519 B08\
    448.121;25103 B08448.49;26578 B08448.50;28221 B08448.51;27656 B08448.52;28732 B08448.53;32296 \
    B08448.54;32808 B08448.55;34686 B08448.56;34764 B08448.57;34885 B08448.58;35184 B08448.59;3498\
    3 B08448.60;35240 B08448.61;35335 B08448.62;35447 B08448.63"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07162 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-50083) 8388608, degreeTerms% "07162 1;0716\
    6 -1;17053 -1;17475 -1;19465 -1;20086 -1;20128 -1;20258 -1;23679 -1;23753 -1;24747 -2;2510\
    3 -2;26647 -2;28221 -2;28490 -2;28732 -2;32664 -2;32808 -2;34730 -1;34764 -1;35153 -1;3518\
    4 -1;35209 -1;35240 -1;35386 -1;35447 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07166 B08448.31;17053 B08448.64;17475 B08448.33;19465 B08448.65;20086 B08448.35;20128 B08448.6\
    6;20258 B08448.37;23679 B08448.67;23753 B08448.39;24747 B08448.68;25103 B08448.41;26647 B08448\
    .69;28221 B08448.43;28490 B08448.70;28732 B08448.45;32664 B08448.71;32808 B08448.47;24747 B084\
    48.72;25103 B08448.49;26647 B08448.73;28221 B08448.51;28490 B08448.74;28732 B08448.53;32664 B0\
    8448.75;32808 B08448.55;34730 B08448.76;34764 B08448.57;35153 B08448.77;35184 B08448.59;35209 \
    B08448.78;35240 B08448.61;35386 B08448.79;35447 B08448.63"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07162 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3892283) 33554432, degreeTerms% "07162 1;0\
    7165 -1;17746 -1;19427 -1;19465 -1;20086 -1;23513 -1;23561 -1;23679 -1;23753 -1;22737 -2;2\
    6578 -2;26647 -2;28221 -2;32175 -2;32296 -2;32664 -2;32808 -2;30506 -1;34885 -1;35153 -1;3\
    5184 -1;35284 -1;35335 -1;35386 -1;35447 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07165 B08448.31;17746 B08448.80;19427 B08448.34;19465 B08448.65;20086 B08448.35;23513 B08448.8\
    1;23561 B08448.38;23679 B08448.67;23753 B08448.39;22737 B08448.82;26578 B08448.42;26647 B08448\
    .69;28221 B08448.43;32175 B08448.83;32296 B08448.46;32664 B08448.71;32808 B08448.47;22737 B084\
    48.84;26578 B08448.50;26647 B08448.73;28221 B08448.51;32175 B08448.85;32296 B08448.54;32664 B0\
    8448.75;32808 B08448.55;30506 B08448.86;34885 B08448.58;35153 B08448.77;35184 B08448.59;35284 \
    B08448.87;35335 B08448.62;35386 B08448.79;35447 B08448.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07162 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-10740149) 67108864, degreeTerms% "07162 1;\
    07164 -1;19396 -1;19916 -1;20128 -1;20258 -1;23513 -1;23561 -1;23679 -1;23753 -1;27520 -2;\
    27656 -2;28490 -2;28732 -2;32175 -2;32296 -2;32664 -2;32808 -2;34941 -1;34983 -1;35209 -1;\
    35240 -1;35284 -1;35335 -1;35386 -1;35447 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07164 B08448.31;19396 B08448.88;19916 B08448.36;20128 B08448.66;20258 B08448.37;23513 B08448.8\
    1;23561 B08448.38;23679 B08448.67;23753 B08448.39;27520 B08448.89;27656 B08448.44;28490 B08448\
    .70;28732 B08448.45;32175 B08448.83;32296 B08448.46;32664 B08448.71;32808 B08448.47;27520 B084\
    48.90;27656 B08448.52;28490 B08448.74;28732 B08448.53;32175 B08448.85;32296 B08448.54;32664 B0\
    8448.75;32808 B08448.55;34941 B08448.91;34983 B08448.60;35209 B08448.78;35240 B08448.61;35284 \
    B08448.87;35335 B08448.62;35386 B08448.79;35447 B08448.63"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07162 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-154945) 16777216, degreeTerms% "07162 1;07\
    163 -1;21828 -1;24519 -1;24747 -1;25103 -1;22737 -1;26578 -1;26647 -1;28221 -1;27520 -1;27\
    656 -1;28490 -1;28732 -1;32175 -1;32296 -1;32664 -1;32808 -1;28077 -1;34686 -1;34730 -1;34\
    764 -1;30506 -1;34885 -1;35153 -1;35184 -1;34941 -1;34983 -1;35209 -1;35240 -1;35284 -1;35\
    335 -1;35386 -1;35447 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07163 B08448.95;21828 B08448.92;24519 B08448.120;24747 B08448.68;25103 B08448.41;22737 B08448.\
    82;26578 B08448.42;26647 B08448.69;28221 B08448.43;27520 B08448.89;27656 B08448.44;28490 B0844\
    8.70;28732 B08448.45;32175 B08448.83;32296 B08448.46;32664 B08448.71;32808 B08448.47;28077 B08\
    448.93;34686 B08448.56;34730 B08448.76;34764 B08448.57;30506 B08448.86;34885 B08448.58;35153 B\
    08448.77;35184 B08448.59;34941 B08448.91;34983 B08448.60;35209 B08448.78;35240 B08448.61;3528\
    4 B08448.87;35335 B08448.62;35386 B08448.79;35447 B08448.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-154945) 16777216, degreeTerms% "07162 1;07\
    163 -1;21828 -1;24519 -1;24747 -1;25103 -1;22737 -1;26578 -1;26647 -1;28221 -1;27520 -1;27\
    656 -1;28490 -1;28732 -1;32175 -1;32296 -1;32664 -1;32808 -1;28077 -1;34686 -1;34730 -1;34\
    764 -1;30506 -1;34885 -1;35153 -1;35184 -1;34941 -1;34983 -1;35209 -1;35240 -1;35284 -1;35\
    335 -1;35386 -1;35447 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1928241) 33554432, degreeTerms% "00644 1;0065\
    0 -1;01593 -1;01814 -1;02876 -1;03403 -1;03015 -1;03487 -1;03576 -1;03740 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00650 B08448.96;01593 B08448.104;01814 B08448.97;02876 B08448.105;03403 B08448.99;03015 B08448\
    .126;03487 B08448.101;03576 B08448.107;03740 B08448.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1847301) 67108864, degreeTerms% "00644 1;0065\
    4 -1;01588 -1;01814 -1;02867 -1;03403 -1;03006 -1;03487 -1;03564 -1;03740 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00654 B08448.96;01588 B08448.0;01814 B08448.97;02867 B08448.98;03403 B08448.99;03006 B08448.10\
    0;03487 B08448.101;03564 B08448.102;03740 B08448.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08496


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1313465) 33554432, degreeTerms% "00644 1;00647 \
    -1;02055 -1;02876 -1;02867 -1;03403 -1;03113 -1;03576 -1;03564 -1;03740 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00647 B08448.96;02055 B08448.108;02867 B08448.98;02876 B08448.105;03403 B08448.99;03113 B08448\
    .109;03564 B08448.102;03576 B08448.107;03740 B08448.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1496121) 33554432, degreeTerms% "00644 1;00645 \
    -1;02266 -1;03015 -1;03006 -1;03487 -1;03113 -1;03576 -1;03564 -1;03740 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00645 B08448.96;02266 B08448.110;03006 B08448.100;03015 B08448.126;03487 B08448.101;03113 B084\
    48.109;03564 B08448.102;03576 B08448.107;03740 B08448.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01579 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-10881) 4194304, degreeTerms% "01579 1;01594 -1;\
    04169 -1;04413 -1;07370 -1;08004 -1;05720 -1;06883 -1;10126 -1;10813 -1;05774 -1;06930 -1;1017\
    2 -1;10866 -1;08501 -1;09426 -1;11382 -1;11719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01594 B08448.0;04169 B08448.111;04413 B08448.2;05720 B08448.112;06883 B08448.4;05774 B08448.11\
    3;06930 B08448.6;08501 B08448.28;09426 B08448.8;07370 B08448.114;08004 B08448.10;10126 B08448.\
    20;10813 B08448.12;10172 B08448.117;10866 B08448.118;11382 B08448.24;11719 B08448.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01579 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (396885) 67108864, degreeTerms% "01579 1;0158\
    9 -1;04293 -1;04413 -1;07694 -1;08004 -1;06481 -1;06883 -1;10504 -1;10813 -1;06537 -1;0693\
    0 -1;10602 -1;10866 -1;09245 -1;09426 -1;11564 -1;11719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01589 B08448.0;04293 B08448.119;04413 B08448.2;06481 B08448.3;06883 B08448.4;06537 B08448.5;06\
    930 B08448.6;09245 B08448.7;09426 B08448.8;07694 B08448.9;08004 B08448.10;10504 B08448.11;1081\
    3 B08448.12;10602 B08448.13;10866 B08448.118;11564 B08448.15;11719 B08448.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01579 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (536923) 67108864, degreeTerms% "01579 1;0158\
    0 -1;07172 -1;07370 -1;07694 -1;08004 -1;09878 -1;10126 -1;10504 -1;10813 -1;09962 -1;1017\
    2 -1;10602 -1;10866 -1;11157 -1;11382 -1;11564 -1;11719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01580 B08448.0;07172 B08448.17;07370 B08448.114;07694 B08448.9;08004 B08448.10;09878 B084\
      48.19;10126 B08448.20;10504 B08448.11;10813 B08448.12;09962 B08448.21;10172 B08448.117;1\
      0602 B08448.13;10866 B08448.118;11157 B08448.23;11382 B08448.24;11564 B08448.15;11719 B0\
      8448.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01579 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (42821) 4194304, degreeTerms% "01579 1;01585 -1;0\
    5242 -1;05720 -1;06481 -1;06883 -1;09878 -1;10126 -1;10504 -1;10813 -1;08365 -1;08501 -1;0924\
    5 -1;09426 -1;11157 -1;11382 -1;11564 -1;11719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01585 B08448.0;05242 B08448.25;05720 B08448.112;06481 B08448.3;06883 B08448.4;08365 B08448.27;\
    08501 B08448.28;09245 B08448.7;09426 B08448.8;09878 B08448.19;10126 B08448.20;10504 B08448.11;\
    10813 B08448.12;11157 B08448.23;11382 B08448.24;11564 B08448.15;11719 B08448.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01579 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (969079) 67108864, degreeTerms% "01579 1;0158\
    2 -1;05333 -1;05774 -1;06537 -1;06930 -1;09962 -1;10172 -1;10602 -1;10866 -1;08365 -1;0850\
    1 -1;09245 -1;09426 -1;11157 -1;11382 -1;11564 -1;11719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01582 B08448.0;05333 B08448.29;05774 B08448.113;06537 B08448.5;06930 B08448.6;08365 B0844\
      8.27;08501 B08448.28;09245 B08448.7;09426 B08448.8;09962 B08448.21;10172 B08448.117;1060\
      2 B08448.13;10866 B08448.118;11157 B08448.23;11382 B08448.24;11564 B08448.15;11719 B0844\
      8.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-193323) 67108864, degreeTerms% "07168 1;07174 -\
    1;16805 -1;17476 -1;19429 -1;20088 -1;19917 -1;20260 -1;23562 -1;23755 -1;24521 -1;25104 -1;26\
    579 -1;28223 -1;27657 -1;28734 -1;32297 -1;32810 -1;24534 -1;25111 -1;26589 -1;28231 -1;27671 \
    -1;28750 -1;32305 -1;32819 -1;34689 -1;34766 -1;34889 -1;35187 -1;34987 -1;35243 -1;35336 -1;3\
    5448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07174 B08448.31;16805 B08448.32;17476 B08448.33;19429 B08448.34;20088 B08448.35;19917 B08448.3\
    6;20260 B08448.37;23562 B08448.38;23755 B08448.39;24521 B08448.120;25104 B08448.41;26579 B0844\
    8.42;28223 B08448.43;27657 B08448.44;28734 B08448.45;32297 B08448.46;32810 B08448.47;24534 B08\
    448.121;25111 B08448.49;26589 B08448.50;28231 B08448.51;27671 B08448.52;28750 B08448.53;32305 \
    B08448.54;32819 B08448.55;34689 B08448.56;34766 B08448.57;34889 B08448.58;35187 B08448.59;3498\
    7 B08448.60;35243 B08448.61;35336 B08448.62;35448 B08448.63"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3117551) 67108864, degreeTerms% "07168 1;07\
    173 -1;17042 -1;17476 -1;19460 -1;20088 -1;20129 -1;20260 -1;23680 -1;23755 -1;24724 -1;25\
    104 -1;26634 -1;28223 -1;28492 -1;28734 -1;32666 -1;32810 -1;24738 -1;25111 -1;26644 -1;28\
    231 -1;28508 -1;28750 -1;32675 -1;32819 -1;34732 -1;34766 -1;35156 -1;35187 -1;35212 -1;35\
    243 -1;35387 -1;35448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07173 B08448.31;17042 B08448.64;17476 B08448.33;19460 B08448.65;20088 B08448.35;20129 B08448.6\
    6;20260 B08448.37;23680 B08448.67;23755 B08448.39;24724 B08448.68;25104 B08448.41;26634 B08448\
    .69;28223 B08448.43;28492 B08448.70;28734 B08448.45;32666 B08448.71;32810 B08448.47;24738 B084\
    48.72;25111 B08448.49;26644 B08448.73;28231 B08448.51;28508 B08448.74;28750 B08448.53;32675 B0\
    8448.75;32819 B08448.55;34732 B08448.76;34766 B08448.57;35156 B08448.77;35187 B08448.59;35212 \
    B08448.78;35243 B08448.61;35387 B08448.79;35448 B08448.63"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-524347) 16777216, degreeTerms% "07168 1;07172 -\
    1;17747 -1;19429 -1;19460 -1;20088 -1;23514 -1;23562 -1;23680 -1;23755 -1;22734 -1;26579 -1;26\
    634 -1;28223 -1;32176 -1;32297 -1;32666 -1;32810 -1;22752 -1;26589 -1;26644 -1;28231 -1;32184 \
    -1;32305 -1;32675 -1;32819 -1;30504 -1;34889 -1;35156 -1;35187 -1;35285 -1;35336 -1;35387 -1;3\
    5448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07172 B08448.31;17747 B08448.80;19429 B08448.34;19460 B08448.65;20088 B08448.35;23514 B08448.8\
    1;23562 B08448.38;23680 B08448.67;23755 B08448.39;22734 B08448.82;26579 B08448.42;26634 B08448\
    .69;28223 B08448.43;32176 B08448.83;32297 B08448.46;32666 B08448.71;32810 B08448.47;22752 B084\
    48.84;26589 B08448.50;26644 B08448.73;28231 B08448.51;32184 B08448.85;32305 B08448.54;32675 B0\
    8448.75;32819 B08448.55;30504 B08448.86;34889 B08448.58;35156 B08448.77;35187 B08448.59;35285 \
    B08448.87;35336 B08448.62;35387 B08448.79;35448 B08448.63"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-663981) 33554432, degreeTerms% "07168 1;07\
    171 -1;19398 -1;19917 -1;20129 -1;20260 -1;23514 -1;23562 -1;23680 -1;23755 -1;27524 -1;27\
    657 -1;28492 -1;28734 -1;32176 -1;32297 -1;32666 -1;32810 -1;27532 -1;27671 -1;28508 -1;28\
    750 -1;32184 -1;32305 -1;32675 -1;32819 -1;34945 -1;34987 -1;35212 -1;35243 -1;35285 -1;35\
    336 -1;35387 -1;35448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07171 B08448.31;19398 B08448.88;19917 B08448.36;20129 B08448.66;20260 B08448.37;23514 B08448.8\
    1;23562 B08448.38;23680 B08448.67;23755 B08448.39;27524 B08448.89;27657 B08448.44;28492 B08448\
    .70;28734 B08448.45;32176 B08448.83;32297 B08448.46;32666 B08448.71;32810 B08448.47;27532 B084\
    48.90;27671 B08448.52;28508 B08448.74;28750 B08448.53;32184 B08448.85;32305 B08448.54;32675 B0\
    8448.75;32819 B08448.55;34945 B08448.91;34987 B08448.60;35212 B08448.78;35243 B08448.61;35285 \
    B08448.87;35336 B08448.62;35387 B08448.79;35448 B08448.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (18225) 8388608, degreeTerms% "07168 1;0717\
    0 -1;21823 -1;24521 -1;24724 -1;25104 -1;22734 -1;26579 -1;26634 -1;28223 -1;27524 -1;2765\
    7 -1;28492 -1;28734 -1;32176 -1;32297 -1;32666 -1;32810 -1;28075 -1;34689 -1;34732 -1;3476\
    6 -1;30504 -1;34889 -1;35156 -1;35187 -1;34945 -1;34987 -1;35212 -1;35243 -1;35285 -1;3533\
    6 -1;35387 -1;35448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07170 B08448.31;21823 B08448.92;24521 B08448.120;24724 B08448.68;25104 B08448.41;22734 B08448.\
    82;26579 B08448.42;26634 B08448.69;28223 B08448.43;27524 B08448.89;27657 B08448.44;28492 B0844\
    8.70;28734 B08448.45;32176 B08448.83;32297 B08448.46;32666 B08448.71;32810 B08448.47;28075 B08\
    448.93;34689 B08448.56;34732 B08448.76;34766 B08448.57;30504 B08448.86;34889 B08448.58;35156 B\
    08448.77;35187 B08448.59;34945 B08448.91;34987 B08448.60;35212 B08448.78;35243 B08448.61;3528\
    5 B08448.87;35336 B08448.62;35387 B08448.79;35448 B08448.63"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (804281) 33554432, degreeTerms% "07168 1;07169 -\
    1;21856 -1;24534 -1;24738 -1;25111 -1;22752 -1;26589 -1;26644 -1;28231 -1;27532 -1;27671 -1;28\
    508 -1;28750 -1;32184 -1;32305 -1;32675 -1;32819 -1;28075 -1;34689 -1;34732 -1;34766 -1;30504 \
    -1;34889 -1;35156 -1;35187 -1;34945 -1;34987 -1;35212 -1;35243 -1;35285 -1;35336 -1;35387 -1;3\
    5448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07169 B08448.31;21856 B08448.94;24534 B08448.121;24738 B08448.72;25111 B08448.49;22752 B08448.\
    84;26589 B08448.50;26644 B08448.73;28231 B08448.51;27532 B08448.90;27671 B08448.52;28508 B0844\
    8.74;28750 B08448.53;32184 B08448.85;32305 B08448.54;32675 B08448.75;32819 B08448.55;28075 B08\
    448.93;34689 B08448.56;34732 B08448.76;34766 B08448.57;30504 B08448.86;34889 B08448.58;35156 B\
    08448.77;35187 B08448.59;34945 B08448.91;34987 B08448.60;35212 B08448.78;35243 B08448.61;3528\
    5 B08448.87;35336 B08448.62;35387 B08448.79;35448 B08448.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-17726011) 67108864, degreeTerms% "00664 1;0067\
    0 -1;01614 -1;01826 -1;02918 -1;03437 -1;02973 -1;03432 -1;03597 -1;03753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00670 B08448.96;01614 B08448.127;01826 B08448.97;02973 B08448.105;03432 B08448.99;02918 B08448\
    .126;03437 B08448.128;03597 B08448.129;03753 B08448.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (4267193) 67108864, degreeTerms% "00664 1;00674 \
    -1;01609 -1;01826 -1;02964 -1;03437 -1;02909 -1;03432 -1;03585 -1;03753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00674 B08448.96;01609 B08448.0;01826 B08448.97;02909 B08448.98;03432 B08448.99;02964 B08448.10\
    0;03437 B08448.128;03585 B08448.102;03753 B08448.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-7635841) 16777216, degreeTerms% "00664 1;0066\
    5 -1;02138 -1;02918 -1;02964 -1;03437 -1;03166 -1;03597 -1;03585 -1;03753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00665 B08448.96;02138 B08448.130;02964 B08448.100;02918 B08448.126;03437 B08448.128;03166 B084\
    48.109;03585 B08448.102;03597 B08448.129;03753 B08448.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08496
end
end

/- ENReplay.Batches.Degree.B0133 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08512


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1514557) 33554432, degreeTerms% "00664 1;00667 -\
    1;02134 -1;02973 -1;02909 -1;03432 -1;03166 -1;03597 -1;03585 -1;03753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00667 B08448.96;02134 B08448.108;02909 B08448.98;02973 B08448.105;03432 B08448.99;03166 B08448\
    .109;03585 B08448.102;03597 B08448.129;03753 B08448.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01600 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (66037) 33554432, degreeTerms% "01600 1;01615 -1;\
    04175 -1;04419 -1;07376 -1;08011 -1;05734 -1;06897 -1;10133 -1;10820 -1;05760 -1;06923 -1;1016\
    5 -1;10859 -1;08508 -1;09433 -1;11389 -1;11726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01615 B08448.0;04175 B08448.111;04419 B08448.2;05734 B08448.112;06897 B08448.4;05760 B08448.11\
    3;06923 B08448.6;08508 B08448.28;09433 B08448.8;07376 B08448.114;08011 B08448.10;10133 B08448.\
    20;10820 B08448.12;10165 B08448.117;10859 B08448.118;11389 B08448.24;11726 B08448.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01600 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-636911) 67108864, degreeTerms% "01600 1;01610 -\
    1;04298 -1;04419 -1;07698 -1;08011 -1;06495 -1;06897 -1;10511 -1;10820 -1;06523 -1;06923 -1;10\
    595 -1;10859 -1;09252 -1;09433 -1;11571 -1;11726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01610 B08448.0;04298 B08448.119;04419 B08448.2;06495 B08448.3;06897 B08448.4;06523 B08448.5;06\
    923 B08448.6;09252 B08448.7;09433 B08448.8;07698 B08448.9;08011 B08448.10;10511 B08448.11;1082\
    0 B08448.12;10595 B08448.13;10859 B08448.118;11571 B08448.15;11726 B08448.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01600 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3916977) 67108864, degreeTerms% "01600 1;01601 \
    -1;07179 -1;07376 -1;07698 -1;08011 -1;09885 -1;10133 -1;10511 -1;10820 -1;09955 -1;10165 -1;1\
    0595 -1;10859 -1;11164 -1;11389 -1;11571 -1;11726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01601 B08448.0;07179 B08448.17;07376 B08448.114;07698 B08448.9;08011 B08448.10;09885 B084\
      48.19;10133 B08448.20;10511 B08448.11;10820 B08448.12;09955 B08448.21;10165 B08448.117;1\
      0595 B08448.13;10859 B08448.118;11164 B08448.23;11389 B08448.24;11571 B08448.15;11726 B0\
      8448.16"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01600 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-218865) 33554432, degreeTerms% "01600 1;01606 -\
    1;05256 -1;05734 -1;06495 -1;06897 -1;09885 -1;10133 -1;10511 -1;10820 -1;08379 -1;08508 -1;09\
    252 -1;09433 -1;11164 -1;11389 -1;11571 -1;11726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01606 B08448.0;05256 B08448.25;05734 B08448.112;06495 B08448.3;06897 B08448.4;08379 B08448.27;\
    08508 B08448.28;09252 B08448.7;09433 B08448.8;09885 B08448.19;10133 B08448.20;10511 B08448.11;\
    10820 B08448.12;11164 B08448.23;11389 B08448.24;11571 B08448.15;11726 B08448.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01600 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (38713) 67108864, degreeTerms% "01600 1;01603 -1;\
    05319 -1;05760 -1;06523 -1;06923 -1;09955 -1;10165 -1;10595 -1;10859 -1;08379 -1;08508 -1;0925\
    2 -1;09433 -1;11164 -1;11389 -1;11571 -1;11726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01603 B08448.0;05319 B08448.29;05760 B08448.113;06523 B08448.5;06923 B08448.6;08379 B0844\
      8.27;08508 B08448.28;09252 B08448.7;09433 B08448.8;09955 B08448.21;10165 B08448.117;1059\
      5 B08448.13;10859 B08448.118;11164 B08448.23;11389 B08448.24;11571 B08448.15;11726 B0844\
      8.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-266495) 33554432, degreeTerms% "07175 1;07181 -\
    1;16806 -1;17477 -1;19430 -1;20089 -1;19918 -1;20261 -1;23563 -1;23756 -1;24523 -1;25106 -1;26\
    580 -1;28224 -1;27658 -1;28735 -1;32298 -1;32811 -1;24532 -1;25110 -1;26588 -1;28230 -1;27670 \
    -1;28749 -1;32304 -1;32818 -1;34690 -1;34767 -1;34890 -1;35188 -1;34988 -1;35244 -1;35337 -1;3\
    5449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07181 B08448.31;16806 B08448.32;17477 B08448.33;19430 B08448.34;20089 B08448.35;19918 B08448.3\
    6;20261 B08448.37;23563 B08448.38;23756 B08448.39;24523 B08448.120;25106 B08448.41;26580 B0844\
    8.42;28224 B08448.43;27658 B08448.44;28735 B08448.45;32298 B08448.46;32811 B08448.47;24532 B08\
    448.121;25110 B08448.49;26588 B08448.50;28230 B08448.51;27670 B08448.52;28749 B08448.53;32304 \
    B08448.54;32818 B08448.55;34690 B08448.56;34767 B08448.57;34890 B08448.58;35188 B08448.59;3498\
    8 B08448.60;35244 B08448.61;35337 B08448.62;35449 B08448.63"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-469453) 33554432, degreeTerms% "07175 1;07180 -\
    1;17043 -1;17477 -1;19461 -1;20089 -1;20130 -1;20261 -1;23681 -1;23756 -1;24737 -1;25106 -1;26\
    643 -1;28224 -1;28493 -1;28735 -1;32667 -1;32811 -1;24725 -1;25110 -1;26635 -1;28230 -1;28507 \
    -1;28749 -1;32674 -1;32818 -1;34733 -1;34767 -1;35157 -1;35188 -1;35213 -1;35244 -1;35388 -1;3\
    5449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07180 B08448.31;17043 B08448.131;17477 B08448.33;19461 B08448.132;20089 B08448.35;20130 B08448\
    .66;20261 B08448.37;23681 B08448.67;23756 B08448.39;24737 B08448.68;25106 B08448.41;26643 B084\
    48.69;28224 B08448.43;28493 B08448.70;28735 B08448.45;32667 B08448.71;32811 B08448.47;24725 B0\
    8448.72;25110 B08448.49;26635 B08448.73;28230 B08448.51;28507 B08448.74;28749 B08448.53;32674 \
    B08448.75;32818 B08448.55;34733 B08448.76;34767 B08448.57;35157 B08448.77;35188 B08448.59;3521\
    3 B08448.78;35244 B08448.61;35388 B08448.79;35449 B08448.63"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2419021) 67108864, degreeTerms% "07175 1;07\
    179 -1;17748 -1;19430 -1;19461 -1;20089 -1;23515 -1;23563 -1;23681 -1;23756 -1;22738 -1;26\
    580 -1;26643 -1;28224 -1;32177 -1;32298 -1;32667 -1;32811 -1;22742 -1;26588 -1;26635 -1;28\
    230 -1;32183 -1;32304 -1;32674 -1;32818 -1;30507 -1;34890 -1;35157 -1;35188 -1;35286 -1;35\
    337 -1;35388 -1;35449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07179 B08448.31;17748 B08448.80;19430 B08448.34;19461 B08448.132;20089 B08448.35;23515 B08448.\
    81;23563 B08448.38;23681 B08448.67;23756 B08448.39;22738 B08448.82;26580 B08448.42;26643 B0844\
    8.69;28224 B08448.43;32177 B08448.83;32298 B08448.46;32667 B08448.71;32811 B08448.47;22742 B08\
    448.84;26588 B08448.50;26635 B08448.73;28230 B08448.51;32183 B08448.85;32304 B08448.54;32674 B\
    08448.75;32818 B08448.55;30507 B08448.86;34890 B08448.58;35157 B08448.77;35188 B08448.59;3528\
    6 B08448.87;35337 B08448.62;35388 B08448.79;35449 B08448.63"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-5457909) 67108864, degreeTerms% "07175 1;07\
    178 -1;19399 -1;19918 -1;20130 -1;20261 -1;23515 -1;23563 -1;23681 -1;23756 -1;27525 -1;27\
    658 -1;28493 -1;28735 -1;32177 -1;32298 -1;32667 -1;32811 -1;27531 -1;27670 -1;28507 -1;28\
    749 -1;32183 -1;32304 -1;32674 -1;32818 -1;34946 -1;34988 -1;35213 -1;35244 -1;35286 -1;35\
    337 -1;35388 -1;35449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07178 B08448.31;19399 B08448.88;19918 B08448.36;20130 B08448.66;20261 B08448.37;23515 B08448.8\
    1;23563 B08448.38;23681 B08448.67;23756 B08448.39;27525 B08448.89;27658 B08448.44;28493 B08448\
    .70;28735 B08448.45;32177 B08448.83;32298 B08448.46;32667 B08448.71;32811 B08448.47;27531 B084\
    48.90;27670 B08448.52;28507 B08448.74;28749 B08448.53;32183 B08448.85;32304 B08448.54;32674 B0\
    8448.75;32818 B08448.55;34946 B08448.91;34988 B08448.60;35213 B08448.78;35244 B08448.61;35286 \
    B08448.87;35337 B08448.62;35388 B08448.79;35449 B08448.63"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (217795) 33554432, degreeTerms% "07175 1;07177 -\
    1;21829 -1;24523 -1;24737 -1;25106 -1;22738 -1;26580 -1;26643 -1;28224 -1;27525 -1;27658 -1;28\
    493 -1;28735 -1;32177 -1;32298 -1;32667 -1;32811 -1;28078 -1;34690 -1;34733 -1;34767 -1;30507 \
    -1;34890 -1;35157 -1;35188 -1;34946 -1;34988 -1;35213 -1;35244 -1;35286 -1;35337 -1;35388 -1;3\
    5449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07177 B08448.31;21829 B08448.92;24523 B08448.120;24737 B08448.68;25106 B08448.41;22738 B08448.\
    82;26580 B08448.42;26643 B08448.69;28224 B08448.43;27525 B08448.89;27658 B08448.44;28493 B0844\
    8.70;28735 B08448.45;32177 B08448.83;32298 B08448.46;32667 B08448.71;32811 B08448.47;28078 B08\
    448.93;34690 B08448.56;34733 B08448.76;34767 B08448.57;30507 B08448.86;34890 B08448.58;35157 B\
    08448.77;35188 B08448.59;34946 B08448.91;34988 B08448.60;35213 B08448.78;35244 B08448.61;3528\
    6 B08448.87;35337 B08448.62;35388 B08448.79;35449 B08448.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1485201) 67108864, degreeTerms% "07175 1;0\
    7176 -1;21835 -1;24532 -1;24725 -1;25110 -1;22742 -1;26588 -1;26635 -1;28230 -1;27531 -1;2\
    7670 -1;28507 -1;28749 -1;32183 -1;32304 -1;32674 -1;32818 -1;28078 -1;34690 -1;34733 -1;3\
    4767 -1;30507 -1;34890 -1;35157 -1;35188 -1;34946 -1;34988 -1;35213 -1;35244 -1;35286 -1;3\
    5337 -1;35388 -1;35449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07176 B08448.31;21835 B08448.94;24532 B08448.121;24725 B08448.72;25110 B08448.49;22742 B08448.\
    84;26588 B08448.50;26635 B08448.73;28230 B08448.51;27531 B08448.90;27670 B08448.52;28507 B0844\
    8.74;28749 B08448.53;32183 B08448.85;32304 B08448.54;32674 B08448.75;32818 B08448.55;28078 B08\
    448.93;34690 B08448.56;34733 B08448.76;34767 B08448.57;30507 B08448.86;34890 B08448.58;35157 B\
    08448.77;35188 B08448.59;34946 B08448.91;34988 B08448.60;35213 B08448.78;35244 B08448.61;3528\
    6 B08448.87;35337 B08448.62;35388 B08448.79;35449 B08448.63"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-526361) 8388608, degreeTerms% "07182 1;07188 -\
    1;16807 -1;17478 -1;19419 -1;20091 -1;19919 -1;20263 -1;23565 -1;23759 -1;24524 -1;25107 -1;26\
    563 -1;28226 -1;27660 -1;28737 -1;32302 -1;32815 -1;24535 -1;25112 -1;26565 -1;28233 -1;27673 \
    -1;28752 -1;32309 -1;32823 -1;34691 -1;34768 -1;34891 -1;35189 -1;34989 -1;35245 -1;35338 -1;3\
    5450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07188 B08448.31;16807 B08448.32;17478 B08448.33;19419 B08448.34;20091 B08448.35;19919 B08448.3\
    6;20263 B08448.37;23565 B08448.38;23759 B08448.39;24524 B08448.120;25107 B08448.41;26563 B0844\
    8.42;28226 B08448.43;27660 B08448.44;28737 B08448.45;32302 B08448.46;32815 B08448.47;24535 B08\
    448.121;25112 B08448.49;26565 B08448.50;28233 B08448.51;27673 B08448.52;28752 B08448.53;32309 \
    B08448.54;32823 B08448.55;34691 B08448.56;34768 B08448.57;34891 B08448.58;35189 B08448.59;3498\
    9 B08448.60;35245 B08448.61;35338 B08448.62;35450 B08448.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1715305) 67108864, degreeTerms% "07182 1;0\
    7187 -1;17054 -1;17478 -1;19452 -1;20091 -1;20132 -1;20263 -1;23684 -1;23759 -1;24748 -1;2\
    5107 -1;26621 -1;28226 -1;28495 -1;28737 -1;32671 -1;32815 -1;24751 -1;25112 -1;26622 -1;2\
    8233 -1;28510 -1;28752 -1;32679 -1;32823 -1;34736 -1;34768 -1;35158 -1;35189 -1;35214 -1;3\
    5245 -1;35389 -1;35450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07187 B08448.31;17054 B08448.64;17478 B08448.33;19452 B08448.65;20091 B08448.35;20132 B08448.6\
    6;20263 B08448.37;23684 B08448.67;23759 B08448.39;24748 B08448.68;25107 B08448.41;26621 B08448\
    .69;28226 B08448.43;28495 B08448.70;28737 B08448.45;32671 B08448.71;32815 B08448.47;24751 B084\
    48.72;25112 B08448.49;26622 B08448.73;28233 B08448.51;28510 B08448.74;28752 B08448.53;32679 B0\
    8448.75;32823 B08448.55;34736 B08448.76;34768 B08448.57;35158 B08448.77;35189 B08448.59;35214 \
    B08448.78;35245 B08448.61;35389 B08448.79;35450 B08448.63"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (272769) 33554432, degreeTerms% "07182 1;07186 -\
    1;17740 -1;19419 -1;19452 -1;20091 -1;23516 -1;23565 -1;23684 -1;23759 -1;22727 -1;26563 -1;26\
    621 -1;28226 -1;32181 -1;32302 -1;32671 -1;32815 -1;22731 -1;26565 -1;26622 -1;28233 -1;32188 \
    -1;32309 -1;32679 -1;32823 -1;30499 -1;34891 -1;35158 -1;35189 -1;35287 -1;35338 -1;35389 -1;3\
    5450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07186 B08448.31;17740 B08448.80;19419 B08448.34;19452 B08448.65;20091 B08448.35;23516 B08448.8\
    1;23565 B08448.38;23684 B08448.67;23759 B08448.39;22727 B08448.82;26563 B08448.42;26621 B08448\
    .69;28226 B08448.43;32181 B08448.83;32302 B08448.46;32671 B08448.71;32815 B08448.47;22731 B084\
    48.84;26565 B08448.50;26622 B08448.73;28233 B08448.51;32188 B08448.85;32309 B08448.54;32679 B0\
    8448.75;32823 B08448.55;30499 B08448.86;34891 B08448.58;35158 B08448.77;35189 B08448.59;35287 \
    B08448.87;35338 B08448.62;35389 B08448.79;35450 B08448.63"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3147949) 33554432, degreeTerms% "07182 1;0\
    7185 -1;19383 -1;19919 -1;20132 -1;20263 -1;23516 -1;23565 -1;23684 -1;23759 -1;27523 -1;2\
    7660 -1;28495 -1;28737 -1;32181 -1;32302 -1;32671 -1;32815 -1;27530 -1;27673 -1;28510 -1;2\
    8752 -1;32188 -1;32309 -1;32679 -1;32823 -1;34947 -1;34989 -1;35214 -1;35245 -1;35287 -1;3\
    5338 -1;35389 -1;35450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07185 B08448.31;19383 B08448.88;19919 B08448.36;20132 B08448.66;20263 B08448.37;23516 B08448.8\
    1;23565 B08448.38;23684 B08448.67;23759 B08448.39;27523 B08448.89;27660 B08448.44;28495 B08448\
    .70;28737 B08448.45;32181 B08448.83;32302 B08448.46;32671 B08448.71;32815 B08448.47;27530 B084\
    48.90;27673 B08448.52;28510 B08448.74;28752 B08448.53;32188 B08448.85;32309 B08448.54;32679 B0\
    8448.75;32823 B08448.55;34947 B08448.91;34989 B08448.60;35214 B08448.78;35245 B08448.61;35287 \
    B08448.87;35338 B08448.62;35389 B08448.79;35450 B08448.63"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08528


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-833917) 67108864, degreeTerms% "07182 1;07184 -\
    1;21826 -1;24524 -1;24748 -1;25107 -1;22727 -1;26563 -1;26621 -1;28226 -1;27523 -1;27660 -1;28\
    495 -1;28737 -1;32181 -1;32302 -1;32671 -1;32815 -1;28081 -1;34691 -1;34736 -1;34768 -1;30499 \
    -1;34891 -1;35158 -1;35189 -1;34947 -1;34989 -1;35214 -1;35245 -1;35287 -1;35338 -1;35389 -1;3\
    5450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07184 B08448.31;21826 B08448.92;24524 B08448.120;24748 B08448.68;25107 B08448.41;22727 B08448.\
    82;26563 B08448.42;26621 B08448.69;28226 B08448.43;27523 B08448.89;27660 B08448.44;28495 B0844\
    8.70;28737 B08448.45;32181 B08448.83;32302 B08448.46;32671 B08448.71;32815 B08448.47;28081 B08\
    448.93;34691 B08448.56;34736 B08448.76;34768 B08448.57;30499 B08448.86;34891 B08448.58;35158 B\
    08448.77;35189 B08448.59;34947 B08448.91;34989 B08448.60;35214 B08448.78;35245 B08448.61;3528\
    7 B08448.87;35338 B08448.62;35389 B08448.79;35450 B08448.63"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (269203) 67108864, degreeTerms% "07182 1;0718\
    3 -1;21850 -1;24535 -1;24751 -1;25112 -1;22731 -1;26565 -1;26622 -1;28233 -1;27530 -1;2767\
    3 -1;28510 -1;28752 -1;32188 -1;32309 -1;32679 -1;32823 -1;28081 -1;34691 -1;34736 -1;3476\
    8 -1;30499 -1;34891 -1;35158 -1;35189 -1;34947 -1;34989 -1;35214 -1;35245 -1;35287 -1;3533\
    8 -1;35389 -1;35450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07183 B08448.31;21850 B08448.94;24535 B08448.121;24751 B08448.72;25112 B08448.49;22731 B08448.\
    84;26565 B08448.50;26622 B08448.73;28233 B08448.51;27530 B08448.90;27673 B08448.52;28510 B0844\
    8.74;28752 B08448.53;32188 B08448.85;32309 B08448.54;32679 B08448.75;32823 B08448.55;28081 B08\
    448.93;34691 B08448.56;34736 B08448.76;34768 B08448.57;30499 B08448.86;34891 B08448.58;35158 B\
    08448.77;35189 B08448.59;34947 B08448.91;34989 B08448.60;35214 B08448.78;35245 B08448.61;3528\
    7 B08448.87;35338 B08448.62;35389 B08448.79;35450 B08448.63"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2726189) 67108864, degreeTerms% "00585 1;00591 \
    -1;01672 -1;01782 -1;03030 -1;03345 -1;03070 -1;03471 -1;03612 -1;03708 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00591 B08448.96;01672 B08448.104;01782 B08448.97;03030 B08448.122;03345 B08448.99;03070 B08448\
    .106;03471 B08448.101;03612 B08448.107;03708 B08448.133"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1297827) 33554432, degreeTerms% "00585 1;00601 \
    -1;01530 -1;01782 -1;02791 -1;03345 -1;02930 -1;03471 -1;03521 -1;03708 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00601 B08448.96;01530 B08448.0;01782 B08448.97;02791 B08448.98;03345 B08448.99;02930 B08448.10\
    0;03471 B08448.101;03521 B08448.134;03708 B08448.133"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2536507) 67108864, degreeTerms% "00585 1;00588 \
    -1;02034 -1;03030 -1;02791 -1;03345 -1;03092 -1;03612 -1;03521 -1;03708 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00588 B08448.96;02034 B08448.108;02791 B08448.98;03030 B08448.122;03345 B08448.99;03092 B08448\
    .109;03521 B08448.134;03612 B08448.107;03708 B08448.133"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-4802853) 67108864, degreeTerms% "00585 1;00586 \
    -1;02245 -1;03070 -1;02930 -1;03471 -1;03092 -1;03612 -1;03521 -1;03708 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00586 B08448.96;02245 B08448.110;02930 B08448.100;03070 B08448.106;03471 B08448.101;03092 B084\
    48.109;03521 B08448.134;03612 B08448.107;03708 B08448.133"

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
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01658 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-306317) 16777216, degreeTerms% "01658 1;01673 -\
    1;04199 -1;04437 -1;07388 -1;08044 -1;05798 -1;06967 -1;10180 -1;10893 -1;05810 -1;06994 -1;10\
    206 -1;10919 -1;08524 -1;09469 -1;11469 -1;11751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01673 B08448.0;04199 B08448.111;04437 B08448.2;05798 B08448.26;06967 B08448.4;05810 B0844\
      8.30;06994 B08448.6;08524 B08448.28;09469 B08448.8;07388 B08448.114;08044 B08448.10;1018\
      0 B08448.20;10893 B08448.12;10206 B08448.22;10919 B08448.14;11469 B08448.24;11751 B08448\
      .16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01658 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-371171) 33554432, degreeTerms% "01658 1;01668 -\
    1;04274 -1;04437 -1;07682 -1;08044 -1;06586 -1;06967 -1;10658 -1;10893 -1;06635 -1;06994 -1;10\
    686 -1;10919 -1;09319 -1;09469 -1;11596 -1;11751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01668 B08448.0;04274 B08448.1;04437 B08448.2;06586 B08448.3;06967 B08448.4;06635 B08448.5;0699\
    4 B08448.6;09319 B08448.7;09469 B08448.8;07682 B08448.135;08044 B08448.10;10658 B08448.11;1089\
    3 B08448.12;10686 B08448.13;10919 B08448.14;11596 B08448.15;11751 B08448.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01658 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (351673) 67108864, degreeTerms% "01658 1;0165\
    9 -1;07193 -1;07388 -1;07682 -1;08044 -1;09983 -1;10180 -1;10658 -1;10893 -1;10011 -1;1020\
    6 -1;10686 -1;10919 -1;11244 -1;11469 -1;11596 -1;11751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01659 B08448.0;07193 B08448.17;07388 B08448.114;07682 B08448.135;08044 B08448.10;09983 B08448.\
    19;10180 B08448.20;10658 B08448.11;10893 B08448.12;10011 B08448.21;10206 B08448.22;10686 B0844\
    8.13;10919 B08448.14;11244 B08448.23;11469 B08448.24;11596 B08448.15;11751 B08448.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01658 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-87991) 67108864, degreeTerms% "01658 1;0166\
    4 -1;05368 -1;05798 -1;06586 -1;06967 -1;09983 -1;10180 -1;10658 -1;10893 -1;08439 -1;0852\
    4 -1;09319 -1;09469 -1;11244 -1;11469 -1;11596 -1;11751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01664 B08448.0;05368 B08448.25;05798 B08448.26;06586 B08448.3;06967 B08448.4;08439 B08448.27;0\
    8524 B08448.28;09319 B08448.7;09469 B08448.8;09983 B08448.19;10180 B08448.20;10658 B08448.11;1\
    0893 B08448.12;11244 B08448.23;11469 B08448.24;11596 B08448.15;11751 B08448.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01658 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (209053) 67108864, degreeTerms% "01658 1;01661 -\
    1;05403 -1;05810 -1;06635 -1;06994 -1;10011 -1;10206 -1;10686 -1;10919 -1;08439 -1;08524 -1;09\
    319 -1;09469 -1;11244 -1;11469 -1;11596 -1;11751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01661 B08448.0;05403 B08448.29;05810 B08448.30;06635 B08448.5;06994 B08448.6;08439 B08448.27;0\
    8524 B08448.28;09319 B08448.7;09469 B08448.8;10011 B08448.21;10206 B08448.22;10686 B08448.13;1\
    0919 B08448.14;11244 B08448.23;11469 B08448.24;11596 B08448.15;11751 B08448.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-983515) 67108864, degreeTerms% "07189 1;07\
    195 -1;16811 -1;17479 -1;19433 -1;20096 -1;19920 -1;20268 -1;23566 -1;23765 -1;24536 -1;25\
    114 -1;26591 -1;28241 -1;27675 -1;28760 -1;32310 -1;32831 -1;24539 -1;25119 -1;26594 -1;28\
    246 -1;27680 -1;28765 -1;32316 -1;32837 -1;34695 -1;34772 -1;34901 -1;35190 -1;34999 -1;35\
    246 -1;35339 -1;35451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07195 B08448.31;16811 B08448.32;17479 B08448.33;19433 B08448.34;20096 B08448.35;19920 B08448.3\
    6;20268 B08448.37;23566 B08448.38;23765 B08448.39;24536 B08448.40;25114 B08448.41;26591 B08448\
    .42;28241 B08448.43;27675 B08448.44;28760 B08448.45;32310 B08448.46;32831 B08448.47;24539 B084\
    48.48;25119 B08448.49;26594 B08448.50;28246 B08448.51;27680 B08448.52;28765 B08448.53;32316 B0\
    8448.54;32837 B08448.55;34695 B08448.56;34772 B08448.57;34901 B08448.58;35190 B08448.59;34999 \
    B08448.60;35246 B08448.61;35339 B08448.62;35451 B08448.63"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-255209) 33554432, degreeTerms% "07189 1;07\
    194 -1;17038 -1;17479 -1;19457 -1;20096 -1;20127 -1;20268 -1;23678 -1;23765 -1;24720 -1;25\
    114 -1;26631 -1;28241 -1;28518 -1;28760 -1;32687 -1;32831 -1;24735 -1;25119 -1;26642 -1;28\
    246 -1;28523 -1;28765 -1;32693 -1;32837 -1;34741 -1;34772 -1;35159 -1;35190 -1;35215 -1;35\
    246 -1;35390 -1;35451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07194 B08448.31;17038 B08448.64;17479 B08448.33;19457 B08448.65;20096 B08448.35;20127 B08448.1\
    36;20268 B08448.37;23678 B08448.137;23765 B08448.39;24720 B08448.68;25114 B08448.41;26631 B084\
    48.69;28241 B08448.43;28518 B08448.70;28760 B08448.45;32687 B08448.71;32831 B08448.47;24735 B0\
    8448.72;25119 B08448.49;26642 B08448.73;28246 B08448.51;28523 B08448.74;28765 B08448.53;32693 \
    B08448.75;32837 B08448.55;34741 B08448.76;34772 B08448.57;35159 B08448.77;35190 B08448.59;3521\
    5 B08448.78;35246 B08448.61;35390 B08448.79;35451 B08448.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (911573) 67108864, degreeTerms% "07189 1;07193 -\
    1;17749 -1;19433 -1;19457 -1;20096 -1;23518 -1;23566 -1;23678 -1;23765 -1;22739 -1;26591 -1;26\
    631 -1;28241 -1;32189 -1;32310 -1;32687 -1;32831 -1;22753 -1;26594 -1;26642 -1;28246 -1;32195 \
    -1;32316 -1;32693 -1;32837 -1;30510 -1;34901 -1;35159 -1;35190 -1;35288 -1;35339 -1;35390 -1;3\
    5451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07193 B08448.31;17749 B08448.80;19433 B08448.34;19457 B08448.65;20096 B08448.35;23518 B08448.8\
    1;23566 B08448.38;23678 B08448.137;23765 B08448.39;22739 B08448.82;26591 B08448.42;26631 B0844\
    8.69;28241 B08448.43;32189 B08448.83;32310 B08448.46;32687 B08448.71;32831 B08448.47;22753 B08\
    448.84;26594 B08448.50;26642 B08448.73;28246 B08448.51;32195 B08448.85;32316 B08448.54;32693 B\
    08448.75;32837 B08448.55;30510 B08448.86;34901 B08448.58;35159 B08448.77;35190 B08448.59;3528\
    8 B08448.87;35339 B08448.62;35390 B08448.79;35451 B08448.63"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (56559) 67108864, degreeTerms% "07189 1;0719\
    2 -1;19402 -1;19920 -1;20127 -1;20268 -1;23518 -1;23566 -1;23678 -1;23765 -1;27549 -1;2767\
    5 -1;28518 -1;28760 -1;32189 -1;32310 -1;32687 -1;32831 -1;27552 -1;27680 -1;28523 -1;2876\
    5 -1;32195 -1;32316 -1;32693 -1;32837 -1;34957 -1;34999 -1;35215 -1;35246 -1;35288 -1;3533\
    9 -1;35390 -1;35451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07192 B08448.31;19402 B08448.88;19920 B08448.36;20127 B08448.136;20268 B08448.37;23518 B08448.\
    81;23566 B08448.38;23678 B08448.137;23765 B08448.39;27549 B08448.89;27675 B08448.44;28518 B084\
    48.70;28760 B08448.45;32189 B08448.83;32310 B08448.46;32687 B08448.71;32831 B08448.47;27552 B0\
    8448.90;27680 B08448.52;28523 B08448.74;28765 B08448.53;32195 B08448.85;32316 B08448.54;32693 \
    B08448.75;32837 B08448.55;34957 B08448.91;34999 B08448.60;35215 B08448.78;35246 B08448.61;3528\
    8 B08448.87;35339 B08448.62;35390 B08448.79;35451 B08448.63"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-120271) 33554432, degreeTerms% "07189 1;07\
    191 -1;21830 -1;24536 -1;24720 -1;25114 -1;22739 -1;26591 -1;26631 -1;28241 -1;27549 -1;27\
    675 -1;28518 -1;28760 -1;32189 -1;32310 -1;32687 -1;32831 -1;28083 -1;34695 -1;34741 -1;34\
    772 -1;30510 -1;34901 -1;35159 -1;35190 -1;34957 -1;34999 -1;35215 -1;35246 -1;35288 -1;35\
    339 -1;35390 -1;35451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07191 B08448.31;21830 B08448.92;24536 B08448.40;24720 B08448.68;25114 B08448.41;22739 B08448.8\
    2;26591 B08448.42;26631 B08448.69;28241 B08448.43;27549 B08448.89;27675 B08448.44;28518 B08448\
    .70;28760 B08448.45;32189 B08448.83;32310 B08448.46;32687 B08448.71;32831 B08448.47;28083 B084\
    48.93;34695 B08448.56;34741 B08448.76;34772 B08448.57;30510 B08448.86;34901 B08448.58;35159 B0\
    8448.77;35190 B08448.59;34957 B08448.91;34999 B08448.60;35215 B08448.78;35246 B08448.61;35288 \
    B08448.87;35339 B08448.62;35390 B08448.79;35451 B08448.63"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08544


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (45927) 16777216, degreeTerms% "07189 1;0719\
    0 -1;21857 -1;24539 -1;24735 -1;25119 -1;22753 -1;26594 -1;26642 -1;28246 -1;27552 -1;2768\
    0 -1;28523 -1;28765 -1;32195 -1;32316 -1;32693 -1;32837 -1;28083 -1;34695 -1;34741 -1;3477\
    2 -1;30510 -1;34901 -1;35159 -1;35190 -1;34957 -1;34999 -1;35215 -1;35246 -1;35288 -1;3533\
    9 -1;35390 -1;35451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07190 B08448.31;21857 B08448.94;24539 B08448.48;24735 B08448.72;25119 B08448.49;22753 B08448.8\
    4;26594 B08448.50;26642 B08448.73;28246 B08448.51;27552 B08448.90;27680 B08448.52;28523 B08448\
    .74;28765 B08448.53;32195 B08448.85;32316 B08448.54;32693 B08448.75;32837 B08448.55;28083 B084\
    48.93;34695 B08448.56;34741 B08448.76;34772 B08448.57;30510 B08448.86;34901 B08448.58;35159 B0\
    8448.77;35190 B08448.59;34957 B08448.91;34999 B08448.60;35215 B08448.78;35246 B08448.61;35288 \
    B08448.87;35339 B08448.62;35390 B08448.79;35451 B08448.63"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4630793) 67108864, degreeTerms% "00616 1;00620 \
    -1;01689 -1;01798 -1;03049 -2;03382 -2;03627 -1;03722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00620 B08448.96;01689 B08448.104;01798 B08448.97;03049 B08448.122;03382 B08448.99;03049 B08448\
    .106;03382 B08448.101;03627 B08448.123;03722 B08448.133"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-851) 33554432, degreeTerms% "00616 1;00627 -1;0\
    1548 -1;01798 -1;02825 -2;03382 -2;03537 -1;03722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00627 B08448.96;01548 B08448.0;01798 B08448.97;02825 B08448.98;03382 B08448.99;02825 B08448.10\
    0;03382 B08448.101;03537 B08448.134;03722 B08448.133"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-823735) 33554432, degreeTerms% "00616 1;00617 -\
    1;02113 -1;03049 -1;02825 -1;03382 -1;03150 -1;03627 -1;03537 -1;03722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00617 B08448.124;02113 B08448.108;02825 B08448.98;03049 B08448.122;03382 B08448.99;03150 B0844\
    8.109;03537 B08448.134;03627 B08448.123;03722 B08448.133"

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

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-823735) 33554432, degreeTerms% "00616 1;00617 -\
    1;02113 -1;03049 -1;02825 -1;03382 -1;03150 -1;03627 -1;03537 -1;03722 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01679 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-181765) 16777216, degreeTerms% "01679 1;01690 -\
    1;04205 -1;04443 -1;07393 -1;08050 -1;05803 -2;06980 -2;10187 -2;10900 -2;08529 -1;09476 -1;11\
    476 -1;11757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01690 B08448.0;04205 B08448.111;04443 B08448.2;05803 B08448.26;06980 B08448.4;05803 B08448.30;\
    06980 B08448.6;08529 B08448.138;09476 B08448.8;07393 B08448.114;08050 B08448.10;10187 B08448.2\
    0;10900 B08448.12;10187 B08448.22;10900 B08448.14;11476 B08448.24;11757 B08448.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01679 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (265755) 67108864, degreeTerms% "01679 1;0168\
    6 -1;04281 -1;04443 -1;07688 -1;08050 -1;06600 -2;06980 -2;10665 -2;10900 -2;09326 -1;0947\
    6 -1;11602 -1;11757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01686 B08448.0;04281 B08448.1;04443 B08448.2;06600 B08448.3;06980 B08448.4;06600 B08448.5;0698\
    0 B08448.6;09326 B08448.7;09476 B08448.8;07688 B08448.135;08050 B08448.10;10665 B08448.11;1090\
    0 B08448.12;10665 B08448.13;10900 B08448.14;11602 B08448.15;11757 B08448.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01679 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-641427) 8388608, degreeTerms% "01679 1;0168\
    0 -1;07199 -1;07393 -1;07688 -1;08050 -1;09990 -2;10187 -2;10665 -2;10900 -2;11251 -1;1147\
    6 -1;11602 -1;11757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01680 B08448.0;07199 B08448.17;07393 B08448.114;07688 B08448.135;08050 B08448.10;09990 B08448.\
    19;10187 B08448.20;10665 B08448.11;10900 B08448.12;09990 B08448.21;10187 B08448.22;10665 B0844\
    8.13;10900 B08448.14;11251 B08448.23;11476 B08448.24;11602 B08448.15;11757 B08448.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01679 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (627657) 67108864, degreeTerms% "01679 1;0168\
    2 -1;05382 -1;05803 -1;06600 -1;06980 -1;09990 -1;10187 -1;10665 -1;10900 -1;08453 -1;0852\
    9 -1;09326 -1;09476 -1;11251 -1;11476 -1;11602 -1;11757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01682 B08448.125;05382 B08448.25;05803 B08448.26;06600 B08448.3;06980 B08448.4;08453 B084\
      48.27;08529 B08448.138;09326 B08448.7;09476 B08448.8;09990 B08448.19;10187 B08448.20;106\
      65 B08448.11;10900 B08448.12;11251 B08448.23;11476 B08448.24;11602 B08448.15;11757 B0844\
      8.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (627657) 67108864, degreeTerms% "01679 1;0168\
    2 -1;05382 -1;05803 -1;06600 -1;06980 -1;09990 -1;10187 -1;10665 -1;10900 -1;08453 -1;0852\
    9 -1;09326 -1;09476 -1;11251 -1;11476 -1;11602 -1;11757 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07196 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-170067) 67108864, degreeTerms% "07196 1;07201 \
    -1;16812 -1;17480 -1;19434 -1;20097 -1;19921 -1;20269 -1;23567 -1;23766 -1;24537 -2;25116 -2;2\
    6592 -2;28242 -2;27676 -2;28761 -2;32311 -2;32832 -2;34696 -1;34773 -1;34902 -1;35191 -1;3500\
    0 -1;35247 -1;35340 -1;35452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07201 B08448.31;16812 B08448.32;17480 B08448.33;19434 B08448.34;20097 B08448.35;19921 B08448.3\
    6;20269 B08448.37;23567 B08448.38;23766 B08448.39;24537 B08448.40;25116 B08448.41;26592 B08448\
    .42;28242 B08448.43;27676 B08448.44;28761 B08448.45;32311 B08448.46;32832 B08448.47;24537 B084\
    48.48;25116 B08448.49;26592 B08448.50;28242 B08448.51;27676 B08448.52;28761 B08448.53;32311 B0\
    8448.54;32832 B08448.55;34696 B08448.139;34773 B08448.57;34902 B08448.58;35191 B08448.59;3500\
    0 B08448.60;35247 B08448.61;35340 B08448.62;35452 B08448.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07196 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-119613) 67108864, degreeTerms% "07196 1;07200 \
    -1;17039 -1;17480 -1;19458 -1;20097 -1;20128 -1;20269 -1;23679 -1;23766 -1;24722 -2;25116 -2;2\
    6633 -2;28242 -2;28519 -2;28761 -2;32688 -2;32832 -2;34742 -1;34773 -1;35160 -1;35191 -1;3521\
    6 -1;35247 -1;35391 -1;35452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07200 B08448.31;17039 B08448.64;17480 B08448.33;19458 B08448.65;20097 B08448.35;20128 B08448.1\
    36;20269 B08448.37;23679 B08448.137;23766 B08448.39;24722 B08448.68;25116 B08448.41;26633 B084\
    48.69;28242 B08448.43;28519 B08448.70;28761 B08448.45;32688 B08448.71;32832 B08448.47;24722 B0\
    8448.72;25116 B08448.49;26633 B08448.73;28242 B08448.51;28519 B08448.74;28761 B08448.53;32688 \
    B08448.75;32832 B08448.55;34742 B08448.76;34773 B08448.57;35160 B08448.77;35191 B08448.59;3521\
    6 B08448.78;35247 B08448.61;35391 B08448.79;35452 B08448.63"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07196 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1675083) 67108864, degreeTerms% "07196 1;0\
    7199 -1;17750 -1;19434 -1;19458 -1;20097 -1;23519 -1;23567 -1;23679 -1;23766 -1;22743 -2;2\
    6592 -2;26633 -2;28242 -2;32190 -2;32311 -2;32688 -2;32832 -2;30512 -1;34902 -1;35160 -1;3\
    5191 -1;35289 -1;35340 -1;35391 -1;35452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07199 B08448.31;17750 B08448.80;19434 B08448.34;19458 B08448.65;20097 B08448.35;23519 B08448.8\
    1;23567 B08448.38;23679 B08448.137;23766 B08448.39;22743 B08448.82;26592 B08448.42;26633 B0844\
    8.69;28242 B08448.43;32190 B08448.83;32311 B08448.46;32688 B08448.71;32832 B08448.47;22743 B08\
    448.84;26592 B08448.50;26633 B08448.73;28242 B08448.51;32190 B08448.85;32311 B08448.54;32688 B\
    08448.75;32832 B08448.55;30512 B08448.86;34902 B08448.58;35160 B08448.77;35191 B08448.59;3528\
    9 B08448.87;35340 B08448.62;35391 B08448.79;35452 B08448.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07196 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1559869) 67108864, degreeTerms% "07196 1;0\
    7198 -1;19403 -1;19921 -1;20128 -1;20269 -1;23519 -1;23567 -1;23679 -1;23766 -1;27550 -2;2\
    7676 -2;28519 -2;28761 -2;32190 -2;32311 -2;32688 -2;32832 -2;34958 -1;35000 -1;35216 -1;3\
    5247 -1;35289 -1;35340 -1;35391 -1;35452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07198 B08448.31;19403 B08448.88;19921 B08448.36;20128 B08448.136;20269 B08448.37;23519 B08448.\
    81;23567 B08448.38;23679 B08448.137;23766 B08448.39;27550 B08448.89;27676 B08448.44;28519 B084\
    48.70;28761 B08448.45;32190 B08448.83;32311 B08448.46;32688 B08448.71;32832 B08448.47;27550 B0\
    8448.90;27676 B08448.52;28519 B08448.74;28761 B08448.53;32190 B08448.85;32311 B08448.54;32688 \
    B08448.75;32832 B08448.55;34958 B08448.91;35000 B08448.60;35216 B08448.78;35247 B08448.61;3528\
    9 B08448.87;35340 B08448.62;35391 B08448.79;35452 B08448.63"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07196 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-157463) 67108864, degreeTerms% "07196 1;07\
    197 -1;21836 -1;24537 -1;24722 -1;25116 -1;22743 -1;26592 -1;26633 -1;28242 -1;27550 -1;27\
    676 -1;28519 -1;28761 -1;32190 -1;32311 -1;32688 -1;32832 -1;28085 -1;34696 -1;34742 -1;34\
    773 -1;30512 -1;34902 -1;35160 -1;35191 -1;34958 -1;35000 -1;35216 -1;35247 -1;35289 -1;35\
    340 -1;35391 -1;35452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07197 B08448.95;21836 B08448.92;24537 B08448.40;24722 B08448.68;25116 B08448.41;22743 B08448.8\
    2;26592 B08448.42;26633 B08448.69;28242 B08448.43;27550 B08448.89;27676 B08448.44;28519 B08448\
    .70;28761 B08448.45;32190 B08448.83;32311 B08448.46;32688 B08448.71;32832 B08448.47;28085 B084\
    48.93;34696 B08448.139;34742 B08448.76;34773 B08448.57;30512 B08448.86;34902 B08448.58;35160 B\
    08448.77;35191 B08448.59;34958 B08448.91;35000 B08448.60;35216 B08448.78;35247 B08448.61;3528\
    9 B08448.87;35340 B08448.62;35391 B08448.79;35452 B08448.63"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-157463) 67108864, degreeTerms% "07196 1;07\
    197 -1;21836 -1;24537 -1;24722 -1;25116 -1;22743 -1;26592 -1;26633 -1;28242 -1;27550 -1;27\
    676 -1;28519 -1;28761 -1;32190 -1;32311 -1;32688 -1;32832 -1;28085 -1;34696 -1;34742 -1;34\
    773 -1;30512 -1;34902 -1;35160 -1;35191 -1;34958 -1;35000 -1;35216 -1;35247 -1;35289 -1;35\
    340 -1;35391 -1;35452 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08560


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-6925) 2097152, degreeTerms% "07202 1;07208 \
    -1;16813 -1;17481 -1;19421 -1;20099 -1;19922 -1;20271 -1;23569 -1;23769 -1;24538 -1;25117 \
    -1;26566 -1;28244 -1;27678 -1;28763 -1;32315 -1;32836 -1;24541 -1;25120 -1;26567 -1;28248 \
    -1;27682 -1;28767 -1;32320 -1;32841 -1;34698 -1;34776 -1;34903 -1;35192 -1;35001 -1;35248 \
    -1;35341 -1;35453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07208 B08448.31;16813 B08448.32;17481 B08448.33;19421 B08448.34;20099 B08448.35;19922 B08448.3\
    6;20271 B08448.37;23569 B08448.38;23769 B08448.39;24538 B08448.40;25117 B08448.41;26566 B08448\
    .42;28244 B08448.43;27678 B08448.44;28763 B08448.45;32315 B08448.46;32836 B08448.47;24541 B084\
    48.48;25120 B08448.49;26567 B08448.50;28248 B08448.51;27682 B08448.52;28767 B08448.53;32320 B0\
    8448.54;32841 B08448.55;34698 B08448.56;34776 B08448.57;34903 B08448.58;35192 B08448.59;35001 \
    B08448.60;35248 B08448.61;35341 B08448.62;35453 B08448.63"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-271069) 8388608, degreeTerms% "07202 1;0720\
    7 -1;17044 -1;17481 -1;19450 -1;20099 -1;20131 -1;20271 -1;23683 -1;23769 -1;24726 -1;2511\
    7 -1;26618 -1;28244 -1;28521 -1;28763 -1;32692 -1;32836 -1;24739 -1;25120 -1;26620 -1;2824\
    8 -1;28525 -1;28767 -1;32697 -1;32841 -1;34745 -1;34776 -1;35161 -1;35192 -1;35217 -1;3524\
    8 -1;35392 -1;35453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07207 B08448.31;17044 B08448.64;17481 B08448.33;19450 B08448.65;20099 B08448.35;20131 B08448.1\
    36;20271 B08448.37;23683 B08448.137;23769 B08448.39;24726 B08448.68;25117 B08448.41;26618 B084\
    48.69;28244 B08448.43;28521 B08448.70;28763 B08448.45;32692 B08448.71;32836 B08448.47;24739 B0\
    8448.72;25120 B08448.49;26620 B08448.73;28248 B08448.51;28525 B08448.74;28767 B08448.53;32697 \
    B08448.75;32841 B08448.55;34745 B08448.76;34776 B08448.57;35161 B08448.77;35192 B08448.59;3521\
    7 B08448.78;35248 B08448.61;35392 B08448.79;35453 B08448.63"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (42143) 4194304, degreeTerms% "07202 1;07206 \
    -1;17741 -1;19421 -1;19450 -1;20099 -1;23520 -1;23569 -1;23683 -1;23769 -1;22728 -1;26566 \
    -1;26618 -1;28244 -1;32194 -1;32315 -1;32692 -1;32836 -1;22732 -1;26567 -1;26620 -1;28248 \
    -1;32199 -1;32320 -1;32697 -1;32841 -1;30500 -1;34903 -1;35161 -1;35192 -1;35290 -1;35341 \
    -1;35392 -1;35453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07206 B08448.31;17741 B08448.80;19421 B08448.34;19450 B08448.65;20099 B08448.35;23520 B08448.8\
    1;23569 B08448.38;23683 B08448.137;23769 B08448.39;22728 B08448.82;26566 B08448.42;26618 B0844\
    8.69;28244 B08448.43;32194 B08448.83;32315 B08448.46;32692 B08448.71;32836 B08448.47;22732 B08\
    448.84;26567 B08448.50;26620 B08448.73;28248 B08448.51;32199 B08448.85;32320 B08448.54;32697 B\
    08448.75;32841 B08448.55;30500 B08448.86;34903 B08448.58;35161 B08448.77;35192 B08448.59;3529\
    0 B08448.87;35341 B08448.62;35392 B08448.79;35453 B08448.63"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1105627) 67108864, degreeTerms% "07202 1;07\
    205 -1;19385 -1;19922 -1;20131 -1;20271 -1;23520 -1;23569 -1;23683 -1;23769 -1;27546 -1;27\
    678 -1;28521 -1;28763 -1;32194 -1;32315 -1;32692 -1;32836 -1;27547 -1;27682 -1;28525 -1;28\
    767 -1;32199 -1;32320 -1;32697 -1;32841 -1;34959 -1;35001 -1;35217 -1;35248 -1;35290 -1;35\
    341 -1;35392 -1;35453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07205 B08448.31;19385 B08448.88;19922 B08448.36;20131 B08448.136;20271 B08448.37;23520 B08448.\
    81;23569 B08448.38;23683 B08448.137;23769 B08448.39;27546 B08448.89;27678 B08448.44;28521 B084\
    48.70;28763 B08448.45;32194 B08448.83;32315 B08448.46;32692 B08448.71;32836 B08448.47;27547 B0\
    8448.90;27682 B08448.52;28525 B08448.74;28767 B08448.53;32199 B08448.85;32320 B08448.54;32697 \
    B08448.75;32841 B08448.55;34959 B08448.91;35001 B08448.60;35217 B08448.78;35248 B08448.61;3529\
    0 B08448.87;35341 B08448.62;35392 B08448.79;35453 B08448.63"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-633507) 33554432, degreeTerms% "07202 1;07204 -\
    1;21833 -1;24538 -1;24726 -1;25117 -1;22728 -1;26566 -1;26618 -1;28244 -1;27546 -1;27678 -1;28\
    521 -1;28763 -1;32194 -1;32315 -1;32692 -1;32836 -1;28088 -1;34698 -1;34745 -1;34776 -1;30500 \
    -1;34903 -1;35161 -1;35192 -1;34959 -1;35001 -1;35217 -1;35248 -1;35290 -1;35341 -1;35392 -1;3\
    5453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07204 B08448.31;21833 B08448.92;24538 B08448.40;24726 B08448.68;25117 B08448.41;22728 B08448.8\
    2;26566 B08448.42;26618 B08448.69;28244 B08448.43;27546 B08448.89;27678 B08448.44;28521 B08448\
    .70;28763 B08448.45;32194 B08448.83;32315 B08448.46;32692 B08448.71;32836 B08448.47;28088 B084\
    48.93;34698 B08448.56;34745 B08448.76;34776 B08448.57;30500 B08448.86;34903 B08448.58;35161 B0\
    8448.77;35192 B08448.59;34959 B08448.91;35001 B08448.60;35217 B08448.78;35248 B08448.61;35290 \
    B08448.87;35341 B08448.62;35392 B08448.79;35453 B08448.63"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-548959) 67108864, degreeTerms% "07202 1;07203 -\
    1;21851 -1;24541 -1;24739 -1;25120 -1;22732 -1;26567 -1;26620 -1;28248 -1;27547 -1;27682 -1;28\
    525 -1;28767 -1;32199 -1;32320 -1;32697 -1;32841 -1;28088 -1;34698 -1;34745 -1;34776 -1;30500 \
    -1;34903 -1;35161 -1;35192 -1;34959 -1;35001 -1;35217 -1;35248 -1;35290 -1;35341 -1;35392 -1;3\
    5453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07203 B08448.31;21851 B08448.94;24541 B08448.48;24739 B08448.72;25120 B08448.49;22732 B08448.8\
    4;26567 B08448.50;26620 B08448.73;28248 B08448.51;27547 B08448.90;27682 B08448.52;28525 B08448\
    .74;28767 B08448.53;32199 B08448.85;32320 B08448.54;32697 B08448.75;32841 B08448.55;28088 B084\
    48.93;34698 B08448.56;34745 B08448.76;34776 B08448.57;30500 B08448.86;34903 B08448.58;35161 B0\
    8448.77;35192 B08448.59;34959 B08448.91;35001 B08448.60;35217 B08448.78;35248 B08448.61;35290 \
    B08448.87;35341 B08448.62;35392 B08448.79;35453 B08448.63"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07209 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2665273) 67108864, degreeTerms% "07209 1;07214 \
    -1;16814 -1;17482 -1;19417 -1;20102 -1;19923 -1;20274 -1;23572 -1;23775 -1;24542 -2;25122 -2;2\
    6561 -2;28253 -2;27687 -2;28772 -2;32330 -2;32851 -2;34699 -1;34777 -1;34904 -1;35193 -1;3500\
    2 -1;35249 -1;35342 -1;35454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07214 B08448.31;16814 B08448.32;17482 B08448.33;19417 B08448.34;20102 B08448.35;19923 B08448.3\
    6;20274 B08448.37;23572 B08448.38;23775 B08448.39;24542 B08448.40;25122 B08448.41;26561 B08448\
    .42;28253 B08448.43;27687 B08448.44;28772 B08448.45;32330 B08448.46;32851 B08448.47;24542 B084\
    48.48;25122 B08448.49;26561 B08448.50;28253 B08448.51;27687 B08448.52;28772 B08448.53;32330 B0\
    8448.54;32851 B08448.55;34699 B08448.56;34777 B08448.57;34904 B08448.58;35193 B08448.59;35002 \
    B08448.60;35249 B08448.61;35342 B08448.62;35454 B08448.63"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07209 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1168663) 67108864, degreeTerms% "07209 1;07213 \
    -1;17055 -1;17482 -1;19448 -1;20102 -1;20133 -1;20274 -1;23687 -1;23775 -1;24753 -2;25122 -2;2\
    6616 -2;28253 -2;28530 -2;28772 -2;32707 -2;32851 -2;34749 -1;34777 -1;35162 -1;35193 -1;3521\
    8 -1;35249 -1;35393 -1;35454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07213 B08448.31;17055 B08448.64;17482 B08448.33;19448 B08448.65;20102 B08448.35;20133 B08448.1\
    36;20274 B08448.37;23687 B08448.137;23775 B08448.39;24753 B08448.68;25122 B08448.41;26616 B084\
    48.69;28253 B08448.43;28530 B08448.70;28772 B08448.45;32707 B08448.71;32851 B08448.47;24753 B0\
    8448.72;25122 B08448.49;26616 B08448.73;28253 B08448.51;28530 B08448.74;28772 B08448.53;32707 \
    B08448.75;32851 B08448.55;34749 B08448.76;34777 B08448.57;35162 B08448.77;35193 B08448.59;3521\
    8 B08448.78;35249 B08448.61;35393 B08448.79;35454 B08448.63"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07209 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (366105) 33554432, degreeTerms% "07209 1;0721\
    2 -1;17737 -1;19417 -1;19448 -1;20102 -1;23522 -1;23572 -1;23687 -1;23775 -1;22726 -2;2656\
    1 -2;26616 -2;28253 -2;32209 -2;32330 -2;32707 -2;32851 -2;30498 -1;34904 -1;35162 -1;3519\
    3 -1;35291 -1;35342 -1;35393 -1;35454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07212 B08448.31;17737 B08448.80;19417 B08448.34;19448 B08448.65;20102 B08448.35;23522 B08448.8\
    1;23572 B08448.38;23687 B08448.137;23775 B08448.39;22726 B08448.82;26561 B08448.42;26616 B0844\
    8.69;28253 B08448.43;32209 B08448.83;32330 B08448.46;32707 B08448.71;32851 B08448.47;22726 B08\
    448.84;26561 B08448.50;26616 B08448.73;28253 B08448.51;32209 B08448.85;32330 B08448.54;32707 B\
    08448.75;32851 B08448.55;30498 B08448.86;34904 B08448.58;35162 B08448.77;35193 B08448.59;3529\
    1 B08448.87;35342 B08448.62;35393 B08448.79;35454 B08448.63"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07209 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (401503) 16777216, degreeTerms% "07209 1;0721\
    1 -1;19380 -1;19923 -1;20133 -1;20274 -1;23522 -1;23572 -1;23687 -1;23775 -1;27545 -2;2768\
    7 -2;28530 -2;28772 -2;32209 -2;32330 -2;32707 -2;32851 -2;34960 -1;35002 -1;35218 -1;3524\
    9 -1;35291 -1;35342 -1;35393 -1;35454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07211 B08448.31;19380 B08448.88;19923 B08448.36;20133 B08448.136;20274 B08448.37;23522 B08448.\
    81;23572 B08448.38;23687 B08448.137;23775 B08448.39;27545 B08448.89;27687 B08448.44;28530 B084\
    48.70;28772 B08448.45;32209 B08448.83;32330 B08448.46;32707 B08448.71;32851 B08448.47;27545 B0\
    8448.90;27687 B08448.52;28530 B08448.74;28772 B08448.53;32209 B08448.85;32330 B08448.54;32707 \
    B08448.75;32851 B08448.55;34960 B08448.91;35002 B08448.60;35218 B08448.78;35249 B08448.61;3529\
    1 B08448.87;35342 B08448.62;35393 B08448.79;35454 B08448.63"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07209 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-599933) 67108864, degreeTerms% "07209 1;07\
    210 -1;21848 -1;24542 -1;24753 -1;25122 -1;22726 -1;26561 -1;26616 -1;28253 -1;27545 -1;27\
    687 -1;28530 -1;28772 -1;32209 -1;32330 -1;32707 -1;32851 -1;28098 -1;34699 -1;34749 -1;34\
    777 -1;30498 -1;34904 -1;35162 -1;35193 -1;34960 -1;35002 -1;35218 -1;35249 -1;35291 -1;35\
    342 -1;35393 -1;35454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07210 B08448.95;21848 B08448.92;24542 B08448.40;24753 B08448.68;25122 B08448.41;22726 B08448.8\
    2;26561 B08448.42;26616 B08448.69;28253 B08448.43;27545 B08448.89;27687 B08448.44;28530 B08448\
    .70;28772 B08448.45;32209 B08448.83;32330 B08448.46;32707 B08448.71;32851 B08448.47;28098 B084\
    48.93;34699 B08448.56;34749 B08448.76;34777 B08448.57;30498 B08448.86;34904 B08448.58;35162 B0\
    8448.77;35193 B08448.59;34960 B08448.91;35002 B08448.60;35218 B08448.78;35249 B08448.61;35291 \
    B08448.87;35342 B08448.62;35393 B08448.79;35454 B08448.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-599933) 67108864, degreeTerms% "07209 1;07\
    210 -1;21848 -1;24542 -1;24753 -1;25122 -1;22726 -1;26561 -1;26616 -1;28253 -1;27545 -1;27\
    687 -1;28530 -1;28772 -1;32209 -1;32330 -1;32707 -1;32851 -1;28098 -1;34699 -1;34749 -1;34\
    777 -1;30498 -1;34904 -1;35162 -1;35193 -1;34960 -1;35002 -1;35218 -1;35249 -1;35291 -1;35\
    342 -1;35393 -1;35454 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07215 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3059849) 67108864, degreeTerms% "07215 1;0\
    7220 -1;16815 -1;17483 -1;19904 -1;20275 -1;19915 -1;20290 -1;23574 -1;23844 -1;24570 -2;2\
    5238 -2;27635 -2;28775 -2;27669 -2;28805 -2;32427 -2;32968 -2;32545 -1;34806 -1;35011 -1;3\
    5301 -1;35018 -1;35309 -1;35479 -1;35566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07220 B08448.140;16815 B08448.141;17483 B08448.142;19904 B08448.143;20275 B08448.144;19915 B08\
    448.145;20290 B08448.146;23574 B08448.147;23844 B08448.148;24570 B08448.149;25238 B08448.150;2\
    7635 B08448.151;28775 B08448.152;27669 B08448.153;28805 B08448.154;32427 B08448.155;32968 B084\
    48.156;24570 B08448.157;25238 B08448.158;27635 B08448.159;28775 B08448.160;27669 B08448.161;28\
    805 B08448.162;32427 B08448.163;32968 B08448.164;32545 B08448.165;34806 B08448.166;35011 B0844\
    8.167;35301 B08448.168;35018 B08448.169;35309 B08448.170;35479 B08448.171;35566 B08448.172"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07215 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (121691) 67108864, degreeTerms% "07215 1;07219 -\
    1;17288 -1;17483 -1;20135 -1;20275 -1;20142 -1;20290 -1;23776 -1;23844 -1;25155 -2;25238 -2;28\
    533 -2;28775 -2;28552 -2;28805 -2;32852 -2;32968 -2;34778 -1;34806 -1;35250 -1;35301 -1;35258 \
    -1;35309 -1;35521 -1;35566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07219 B08448.140;17288 B08448.173;17483 B08448.142;20135 B08448.174;20275 B08448.144;20142 B08\
    448.175;20290 B08448.146;23776 B08448.176;23844 B08448.148;25155 B08448.177;25238 B08448.150;2\
    8533 B08448.178;28775 B08448.152;28552 B08448.179;28805 B08448.154;32852 B08448.180;32968 B084\
    48.156;25155 B08448.181;25238 B08448.158;28533 B08448.182;28775 B08448.160;28552 B08448.183;28\
    805 B08448.162;32852 B08448.184;32968 B08448.164;34778 B08448.185;34806 B08448.166;35250 B0844\
    8.186;35301 B08448.168;35258 B08448.187;35309 B08448.170;35521 B08448.188;35566 B08448.172"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07215 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-99145) 16777216, degreeTerms% "07215 1;07218 -\
    1;18938 -1;19904 -1;20135 -1;20275 -1;23526 -1;23574 -1;23776 -1;23844 -1;27465 -2;27635 -2;28\
    533 -2;28775 -2;32331 -2;32427 -2;32852 -2;32968 -2;33109 -1;35011 -1;35250 -1;35301 -1;35455 \
    -1;35479 -1;35521 -1;35566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07218 B08448.140;18938 B08448.189;19904 B08448.143;20135 B08448.174;20275 B08448.144;23526 B08\
    448.190;23574 B08448.147;23776 B08448.176;23844 B08448.148;27465 B08448.191;27635 B08448.151;2\
    8533 B08448.178;28775 B08448.152;32331 B08448.192;32427 B08448.155;32852 B08448.180;32968 B084\
    48.156;27465 B08448.193;27635 B08448.159;28533 B08448.182;28775 B08448.160;32331 B08448.194;32\
    427 B08448.163;32852 B08448.184;32968 B08448.164;33109 B08448.195;35011 B08448.167;35250 B0844\
    8.186;35301 B08448.168;35455 B08448.196;35479 B08448.171;35521 B08448.188;35566 B08448.172"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07215 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-217439) 67108864, degreeTerms% "07215 1;07217 \
    -1;18958 -1;19915 -1;20142 -1;20290 -1;23526 -1;23574 -1;23776 -1;23844 -1;27489 -2;27669 -2;2\
    8552 -2;28805 -2;32331 -2;32427 -2;32852 -2;32968 -2;33118 -1;35018 -1;35258 -1;35309 -1;3545\
    5 -1;35479 -1;35521 -1;35566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07217 B08448.140;18958 B08448.197;19915 B08448.145;20142 B08448.175;20290 B08448.146;23526 B08\
    448.190;23574 B08448.147;23776 B08448.176;23844 B08448.148;27489 B08448.198;27669 B08448.153;2\
    8552 B08448.179;28805 B08448.154;32331 B08448.192;32427 B08448.155;32852 B08448.180;32968 B084\
    48.156;27489 B08448.199;27669 B08448.161;28552 B08448.183;28805 B08448.162;32331 B08448.194;32\
    427 B08448.163;32852 B08448.184;32968 B08448.164;33118 B08448.200;35018 B08448.169;35258 B0844\
    8.187;35309 B08448.170;35455 B08448.196;35479 B08448.171;35521 B08448.188;35566 B08448.172"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08560
end
end

/- ENReplay.Batches.Degree.B0134 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08576


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07215 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3348169) 67108864, degreeTerms% "07215 1;07\
    216 -1;22104 -1;24570 -1;25155 -1;25238 -1;27465 -1;27635 -1;28533 -1;28775 -1;27489 -1;27\
    669 -1;28552 -1;28805 -1;32331 -1;32427 -1;32852 -1;32968 -1;23623 -1;32545 -1;34778 -1;34\
    806 -1;33109 -1;35011 -1;35250 -1;35301 -1;33118 -1;35018 -1;35258 -1;35309 -1;35455 -1;35\
    479 -1;35521 -1;35566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07216 B08448.201;22104 B08448.202;24570 B08448.149;25155 B08448.177;25238 B08448.150;27465 B08\
    448.191;27635 B08448.151;28533 B08448.178;28775 B08448.152;27489 B08448.198;27669 B08448.153;2\
    8552 B08448.179;28805 B08448.154;32331 B08448.192;32427 B08448.155;32852 B08448.180;32968 B084\
    48.156;23623 B08448.203;32545 B08448.165;34778 B08448.185;34806 B08448.166;33109 B08448.195;35\
    011 B08448.167;35250 B08448.186;35301 B08448.168;33118 B08448.200;35018 B08448.169;35258 B0844\
    8.187;35309 B08448.170;35455 B08448.196;35479 B08448.171;35521 B08448.188;35566 B08448.172"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3348169) 67108864, degreeTerms% "07215 1;07\
    216 -1;22104 -1;24570 -1;25155 -1;25238 -1;27465 -1;27635 -1;28533 -1;28775 -1;27489 -1;27\
    669 -1;28552 -1;28805 -1;32331 -1;32427 -1;32852 -1;32968 -1;23623 -1;32545 -1;34778 -1;34\
    806 -1;33109 -1;35011 -1;35250 -1;35301 -1;33118 -1;35018 -1;35258 -1;35309 -1;35455 -1;35\
    479 -1;35521 -1;35566 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07221 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2930363) 67108864, degreeTerms% "07221 1;07225 \
    -1;16816 -1;17484 -1;19906 -2;20277 -2;23575 -1;23845 -1;24571 -2;25240 -2;27639 -4;28778 -4;3\
    2428 -2;32969 -2;32546 -1;34807 -1;35012 -2;35302 -2;35480 -1;35567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07225 B08448.140;16816 B08448.141;17484 B08448.142;19906 B08448.143;20277 B08448.144;19906 B08\
    448.145;20277 B08448.146;23575 B08448.147;23845 B08448.148;24571 B08448.149;25240 B08448.150;2\
    7639 B08448.151;28778 B08448.152;27639 B08448.153;28778 B08448.154;32428 B08448.155;32969 B084\
    48.156;24571 B08448.157;25240 B08448.158;27639 B08448.159;28778 B08448.160;27639 B08448.161;28\
    778 B08448.162;32428 B08448.163;32969 B08448.164;32546 B08448.165;34807 B08448.166;35012 B0844\
    8.167;35302 B08448.168;35012 B08448.169;35302 B08448.170;35480 B08448.171;35567 B08448.172"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07221 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-9941895) 67108864, degreeTerms% "07221 1;07224 \
    -1;17289 -1;17484 -1;20136 -2;20277 -2;23777 -1;23845 -1;25157 -2;25240 -2;28535 -4;28778 -4;3\
    2853 -2;32969 -2;34779 -1;34807 -1;35251 -2;35302 -2;35522 -1;35567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07224 B08448.140;17289 B08448.173;17484 B08448.142;20136 B08448.174;20277 B08448.144;20136 B08\
    448.175;20277 B08448.146;23777 B08448.176;23845 B08448.148;25157 B08448.177;25240 B08448.150;2\
    8535 B08448.178;28778 B08448.152;28535 B08448.179;28778 B08448.154;32853 B08448.180;32969 B084\
    48.156;25157 B08448.181;25240 B08448.158;28535 B08448.182;28778 B08448.160;28535 B08448.183;28\
    778 B08448.162;32853 B08448.184;32969 B08448.164;34779 B08448.185;34807 B08448.166;35251 B0844\
    8.186;35302 B08448.168;35251 B08448.187;35302 B08448.170;35522 B08448.188;35567 B08448.172"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07221 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-537) 16777216, degreeTerms% "07221 1;07223 \
    -1;18942 -1;19906 -1;20136 -1;20277 -1;23527 -1;23575 -1;23777 -1;23845 -1;27468 -2;27639 \
    -2;28535 -2;28778 -2;32332 -2;32428 -2;32853 -2;32969 -2;33112 -1;35012 -1;35251 -1;35302 \
    -1;35456 -1;35480 -1;35522 -1;35567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07223 B08448.204;18942 B08448.189;19906 B08448.143;20136 B08448.174;20277 B08448.144;23527 B08\
    448.190;23575 B08448.147;23777 B08448.176;23845 B08448.148;27468 B08448.191;27639 B08448.151;2\
    8535 B08448.178;28778 B08448.152;32332 B08448.192;32428 B08448.155;32853 B08448.180;32969 B084\
    48.156;27468 B08448.193;27639 B08448.159;28535 B08448.182;28778 B08448.160;32332 B08448.194;32\
    428 B08448.163;32853 B08448.184;32969 B08448.164;33112 B08448.195;35012 B08448.167;35251 B0844\
    8.186;35302 B08448.168;35456 B08448.196;35480 B08448.171;35522 B08448.188;35567 B08448.172"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-537) 16777216, degreeTerms% "07221 1;07223 \
    -1;18942 -1;19906 -1;20136 -1;20277 -1;23527 -1;23575 -1;23777 -1;23845 -1;27468 -2;27639 \
    -2;28535 -2;28778 -2;32332 -2;32428 -2;32853 -2;32969 -2;33112 -1;35012 -1;35251 -1;35302 \
    -1;35456 -1;35480 -1;35522 -1;35567 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07221 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2311307) 33554432, degreeTerms% "07221 1;07222 \
    -1;22105 -1;24571 -1;25157 -1;25240 -1;27468 -2;27639 -2;28535 -2;28778 -2;32332 -1;32428 -1;3\
    2853 -1;32969 -1;23624 -1;32546 -1;34779 -1;34807 -1;33112 -2;35012 -2;35251 -2;35302 -2;3545\
    6 -1;35480 -1;35522 -1;35567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07222 B08448.201;22105 B08448.202;24571 B08448.149;25157 B08448.177;25240 B08448.150;27468 B08\
    448.191;27639 B08448.151;28535 B08448.178;28778 B08448.152;27468 B08448.198;27639 B08448.153;2\
    8535 B08448.179;28778 B08448.154;32332 B08448.192;32428 B08448.155;32853 B08448.180;32969 B084\
    48.156;23624 B08448.203;32546 B08448.165;34779 B08448.185;34807 B08448.166;33112 B08448.195;35\
    012 B08448.167;35251 B08448.186;35302 B08448.168;33112 B08448.200;35012 B08448.169;35251 B0844\
    8.187;35302 B08448.170;35456 B08448.196;35480 B08448.171;35522 B08448.188;35567 B08448.172"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2311307) 33554432, degreeTerms% "07221 1;07222 \
    -1;22105 -1;24571 -1;25157 -1;25240 -1;27468 -2;27639 -2;28535 -2;28778 -2;32332 -1;32428 -1;3\
    2853 -1;32969 -1;23624 -1;32546 -1;34779 -1;34807 -1;33112 -2;35012 -2;35251 -2;35302 -2;3545\
    6 -1;35480 -1;35522 -1;35567 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07226 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-999167) 33554432, degreeTerms% "07226 1;07232 -\
    1;16817 -1;17485 -1;19905 -1;20278 -1;19911 -1;20291 -1;23576 -1;23846 -1;24563 -1;25239 -1;27\
    636 -1;28777 -1;27648 -1;28797 -1;32429 -1;32970 -1;24572 -1;25241 -1;27638 -1;28779 -1;27663 \
    -1;28806 -1;32430 -1;32971 -1;32530 -1;34808 -1;35013 -1;35303 -1;35019 -1;35310 -1;35481 -1;3\
    5568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07232 B08448.140;16817 B08448.141;17485 B08448.142;19905 B08448.143;20278 B08448.144;19911 B08\
    448.145;20291 B08448.146;23576 B08448.147;23846 B08448.148;24563 B08448.149;25239 B08448.150;2\
    7636 B08448.151;28777 B08448.152;27648 B08448.153;28797 B08448.154;32429 B08448.155;32970 B084\
    48.156;24572 B08448.157;25241 B08448.158;27638 B08448.159;28779 B08448.160;27663 B08448.161;28\
    806 B08448.162;32430 B08448.163;32971 B08448.164;32530 B08448.165;34808 B08448.166;35013 B0844\
    8.167;35303 B08448.168;35019 B08448.169;35310 B08448.170;35481 B08448.171;35568 B08448.172"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07226 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1912689) 33554432, degreeTerms% "07226 1;07\
    231 -1;17290 -1;17485 -1;20137 -1;20278 -1;20143 -1;20291 -1;23778 -1;23846 -1;25156 -1;25\
    239 -1;28534 -1;28777 -1;28544 -1;28797 -1;32854 -1;32970 -1;25158 -1;25241 -1;28536 -1;28\
    779 -1;28553 -1;28806 -1;32855 -1;32971 -1;34780 -1;34808 -1;35252 -1;35303 -1;35259 -1;35\
    310 -1;35523 -1;35568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07231 B08448.140;17290 B08448.173;17485 B08448.142;20137 B08448.174;20278 B08448.144;20143 B08\
    448.175;20291 B08448.146;23778 B08448.176;23846 B08448.148;25156 B08448.177;25239 B08448.150;2\
    8534 B08448.178;28777 B08448.152;28544 B08448.179;28797 B08448.154;32854 B08448.180;32970 B084\
    48.156;25158 B08448.181;25241 B08448.158;28536 B08448.182;28779 B08448.160;28553 B08448.183;28\
    806 B08448.162;32855 B08448.184;32971 B08448.164;34780 B08448.185;34808 B08448.166;35252 B0844\
    8.186;35303 B08448.168;35259 B08448.187;35310 B08448.170;35523 B08448.188;35568 B08448.172"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07226 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3352135) 67108864, degreeTerms% "07226 1;0\
    7230 -1;18941 -1;19905 -1;20137 -1;20278 -1;23528 -1;23576 -1;23778 -1;23846 -1;27466 -1;2\
    7636 -1;28534 -1;28777 -1;32333 -1;32429 -1;32854 -1;32970 -1;27467 -1;27638 -1;28536 -1;2\
    8779 -1;32334 -1;32430 -1;32855 -1;32971 -1;33091 -1;35013 -1;35252 -1;35303 -1;35457 -1;3\
    5481 -1;35523 -1;35568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07230 B08448.140;18941 B08448.189;19905 B08448.143;20137 B08448.174;20278 B08448.144;23528 B08\
    448.190;23576 B08448.147;23778 B08448.176;23846 B08448.148;27466 B08448.191;27636 B08448.151;2\
    8534 B08448.178;28777 B08448.152;32333 B08448.192;32429 B08448.155;32854 B08448.180;32970 B084\
    48.156;27467 B08448.193;27638 B08448.159;28536 B08448.182;28779 B08448.160;32334 B08448.194;32\
    430 B08448.163;32855 B08448.184;32971 B08448.164;33091 B08448.195;35013 B08448.167;35252 B0844\
    8.186;35303 B08448.168;35457 B08448.196;35481 B08448.171;35523 B08448.188;35568 B08448.172"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07226 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1371141) 67108864, degreeTerms% "07226 1;0\
    7229 -1;18955 -1;19911 -1;20143 -1;20291 -1;23528 -1;23576 -1;23778 -1;23846 -1;27476 -1;2\
    7648 -1;28544 -1;28797 -1;32333 -1;32429 -1;32854 -1;32970 -1;27483 -1;27663 -1;28553 -1;2\
    8806 -1;32334 -1;32430 -1;32855 -1;32971 -1;33094 -1;35019 -1;35259 -1;35310 -1;35457 -1;3\
    5481 -1;35523 -1;35568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07229 B08448.140;18955 B08448.197;19911 B08448.145;20143 B08448.175;20291 B08448.146;23528 B08\
    448.190;23576 B08448.147;23778 B08448.176;23846 B08448.148;27476 B08448.198;27648 B08448.153;2\
    8544 B08448.179;28797 B08448.154;32333 B08448.192;32429 B08448.155;32854 B08448.180;32970 B084\
    48.156;27483 B08448.199;27663 B08448.161;28553 B08448.183;28806 B08448.162;32334 B08448.194;32\
    430 B08448.163;32855 B08448.184;32971 B08448.164;33094 B08448.200;35019 B08448.169;35259 B0844\
    8.187;35310 B08448.170;35457 B08448.196;35481 B08448.171;35523 B08448.188;35568 B08448.172"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07226 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-4175349) 67108864, degreeTerms% "07226 1;0\
    7228 -1;22084 -1;24563 -1;25156 -1;25239 -1;27466 -1;27636 -1;28534 -1;28777 -1;27476 -1;2\
    7648 -1;28544 -1;28797 -1;32333 -1;32429 -1;32854 -1;32970 -1;23615 -1;32530 -1;34780 -1;3\
    4808 -1;33091 -1;35013 -1;35252 -1;35303 -1;33094 -1;35019 -1;35259 -1;35310 -1;35457 -1;3\
    5481 -1;35523 -1;35568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07228 B08448.140;22084 B08448.202;24563 B08448.149;25156 B08448.177;25239 B08448.150;27466 B08\
    448.191;27636 B08448.151;28534 B08448.178;28777 B08448.152;27476 B08448.198;27648 B08448.153;2\
    8544 B08448.179;28797 B08448.154;32333 B08448.192;32429 B08448.155;32854 B08448.180;32970 B084\
    48.156;23615 B08448.203;32530 B08448.165;34780 B08448.185;34808 B08448.166;33091 B08448.195;35\
    013 B08448.167;35252 B08448.186;35303 B08448.168;33094 B08448.200;35019 B08448.169;35259 B0844\
    8.187;35310 B08448.170;35457 B08448.196;35481 B08448.171;35523 B08448.188;35568 B08448.172"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07226 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3697759) 67108864, degreeTerms% "07226 1;0\
    7227 -1;22099 -1;24572 -1;25158 -1;25241 -1;27467 -1;27638 -1;28536 -1;28779 -1;27483 -1;2\
    7663 -1;28553 -1;28806 -1;32334 -1;32430 -1;32855 -1;32971 -1;23615 -1;32530 -1;34780 -1;3\
    4808 -1;33091 -1;35013 -1;35252 -1;35303 -1;33094 -1;35019 -1;35259 -1;35310 -1;35457 -1;3\
    5481 -1;35523 -1;35568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07227 B08448.140;22099 B08448.205;24572 B08448.157;25158 B08448.181;25241 B08448.158;27467 B08\
    448.193;27638 B08448.159;28536 B08448.182;28779 B08448.160;27483 B08448.199;27663 B08448.161;2\
    8553 B08448.183;28806 B08448.162;32334 B08448.194;32430 B08448.163;32855 B08448.184;32971 B084\
    48.164;23615 B08448.203;32530 B08448.165;34780 B08448.185;34808 B08448.166;33091 B08448.195;35\
    013 B08448.167;35252 B08448.186;35303 B08448.168;33094 B08448.200;35019 B08448.169;35259 B0844\
    8.187;35310 B08448.170;35457 B08448.196;35481 B08448.171;35523 B08448.188;35568 B08448.172"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07233 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3040771) 33554432, degreeTerms% "07233 1;0\
    7239 -1;16819 -1;17486 -1;19908 -1;20280 -1;19919 -1;20293 -1;23577 -1;23848 -1;24574 -1;2\
    5242 -1;27642 -1;28781 -1;27672 -1;28808 -1;32431 -1;32973 -1;24576 -1;25243 -1;27643 -1;2\
    8782 -1;27673 -1;28809 -1;32432 -1;32974 -1;32542 -1;34811 -1;35016 -1;35307 -1;35022 -1;3\
    5314 -1;35485 -1;35569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07239 B08448.140;16819 B08448.141;17486 B08448.142;19908 B08448.143;20280 B08448.144;19919 B08\
    448.145;20293 B08448.146;23577 B08448.147;23848 B08448.148;24574 B08448.149;25242 B08448.150;2\
    7642 B08448.151;28781 B08448.152;27672 B08448.153;28808 B08448.154;32431 B08448.155;32973 B084\
    48.156;24576 B08448.157;25243 B08448.158;27643 B08448.159;28782 B08448.160;27673 B08448.161;28\
    809 B08448.162;32432 B08448.163;32974 B08448.164;32542 B08448.165;34811 B08448.166;35016 B0844\
    8.167;35307 B08448.168;35022 B08448.169;35314 B08448.170;35485 B08448.171;35569 B08448.172"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07233 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1929835) 67108864, degreeTerms% "07233 1;0\
    7238 -1;17280 -1;17486 -1;20139 -1;20280 -1;20145 -1;20293 -1;23780 -1;23848 -1;25159 -1;2\
    5242 -1;28538 -1;28781 -1;28555 -1;28808 -1;32857 -1;32973 -1;25161 -1;25243 -1;28539 -1;2\
    8782 -1;28556 -1;28809 -1;32858 -1;32974 -1;34782 -1;34811 -1;35256 -1;35307 -1;35263 -1;3\
    5314 -1;35524 -1;35569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07238 B08448.140;17280 B08448.173;17486 B08448.142;20139 B08448.174;20280 B08448.144;20145 B08\
    448.175;20293 B08448.146;23780 B08448.176;23848 B08448.148;25159 B08448.177;25242 B08448.150;2\
    8538 B08448.178;28781 B08448.152;28555 B08448.179;28808 B08448.154;32857 B08448.180;32973 B084\
    48.156;25161 B08448.181;25243 B08448.158;28539 B08448.182;28782 B08448.160;28556 B08448.183;28\
    809 B08448.162;32858 B08448.184;32974 B08448.164;34782 B08448.185;34811 B08448.166;35256 B0844\
    8.186;35307 B08448.168;35263 B08448.187;35314 B08448.170;35524 B08448.188;35569 B08448.172"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08592


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07233 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (3466689) 67108864, degreeTerms% "07233 1;07237 -\
    1;18943 -1;19908 -1;20139 -1;20280 -1;23529 -1;23577 -1;23780 -1;23848 -1;27471 -1;27642 -1;28\
    538 -1;28781 -1;32335 -1;32431 -1;32857 -1;32973 -1;27472 -1;27643 -1;28539 -1;28782 -1;32336 \
    -1;32432 -1;32858 -1;32974 -1;33105 -1;35016 -1;35256 -1;35307 -1;35461 -1;35485 -1;35524 -1;3\
    5569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07237 B08448.140;18943 B08448.189;19908 B08448.143;20139 B08448.174;20280 B08448.144;23529 B08\
    448.190;23577 B08448.147;23780 B08448.176;23848 B08448.148;27471 B08448.191;27642 B08448.151;2\
    8538 B08448.178;28781 B08448.152;32335 B08448.192;32431 B08448.155;32857 B08448.180;32973 B084\
    48.156;27472 B08448.193;27643 B08448.159;28539 B08448.182;28782 B08448.160;32336 B08448.194;32\
    432 B08448.163;32858 B08448.184;32974 B08448.164;33105 B08448.195;35016 B08448.167;35256 B0844\
    8.186;35307 B08448.168;35461 B08448.196;35485 B08448.171;35524 B08448.188;35569 B08448.172"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07233 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (693515) 67108864, degreeTerms% "07233 1;0723\
    6 -1;18959 -1;19919 -1;20145 -1;20293 -1;23529 -1;23577 -1;23780 -1;23848 -1;27492 -1;2767\
    2 -1;28555 -1;28808 -1;32335 -1;32431 -1;32857 -1;32973 -1;27493 -1;27673 -1;28556 -1;2880\
    9 -1;32336 -1;32432 -1;32858 -1;32974 -1;33108 -1;35022 -1;35263 -1;35314 -1;35461 -1;3548\
    5 -1;35524 -1;35569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07236 B08448.140;18959 B08448.197;19919 B08448.145;20145 B08448.175;20293 B08448.146;23529 B08\
    448.190;23577 B08448.147;23780 B08448.176;23848 B08448.148;27492 B08448.198;27672 B08448.153;2\
    8555 B08448.179;28808 B08448.154;32335 B08448.192;32431 B08448.155;32857 B08448.180;32973 B084\
    48.156;27493 B08448.199;27673 B08448.161;28556 B08448.183;28809 B08448.162;32336 B08448.194;32\
    432 B08448.163;32858 B08448.184;32974 B08448.164;33108 B08448.200;35022 B08448.169;35263 B0844\
    8.187;35314 B08448.170;35461 B08448.196;35485 B08448.171;35524 B08448.188;35569 B08448.172"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07233 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-5953837) 33554432, degreeTerms% "07233 1;07\
    235 -1;22090 -1;24574 -1;25159 -1;25242 -1;27471 -1;27642 -1;28538 -1;28781 -1;27492 -1;27\
    672 -1;28555 -1;28808 -1;32335 -1;32431 -1;32857 -1;32973 -1;23621 -1;32542 -1;34782 -1;34\
    811 -1;33105 -1;35016 -1;35256 -1;35307 -1;33108 -1;35022 -1;35263 -1;35314 -1;35461 -1;35\
    485 -1;35524 -1;35569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07235 B08448.140;22090 B08448.202;24574 B08448.149;25159 B08448.177;25242 B08448.150;27471 B08\
    448.191;27642 B08448.151;28538 B08448.178;28781 B08448.152;27492 B08448.198;27672 B08448.153;2\
    8555 B08448.179;28808 B08448.154;32335 B08448.192;32431 B08448.155;32857 B08448.180;32973 B084\
    48.156;23621 B08448.203;32542 B08448.165;34782 B08448.185;34811 B08448.166;33105 B08448.195;35\
    016 B08448.167;35256 B08448.186;35307 B08448.168;33108 B08448.200;35022 B08448.169;35263 B0844\
    8.187;35314 B08448.170;35461 B08448.196;35485 B08448.171;35524 B08448.188;35569 B08448.172"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07233 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1376945) 8388608, degreeTerms% "07233 1;07234 -\
    1;22102 -1;24576 -1;25161 -1;25243 -1;27472 -1;27643 -1;28539 -1;28782 -1;27493 -1;27673 -1;28\
    556 -1;28809 -1;32336 -1;32432 -1;32858 -1;32974 -1;23621 -1;32542 -1;34782 -1;34811 -1;33105 \
    -1;35016 -1;35256 -1;35307 -1;33108 -1;35022 -1;35263 -1;35314 -1;35461 -1;35485 -1;35524 -1;3\
    5569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07234 B08448.140;22102 B08448.205;24576 B08448.157;25161 B08448.181;25243 B08448.158;27472 B08\
    448.193;27643 B08448.159;28539 B08448.182;28782 B08448.160;27493 B08448.199;27673 B08448.161;2\
    8556 B08448.183;28809 B08448.162;32336 B08448.194;32432 B08448.163;32858 B08448.184;32974 B084\
    48.164;23621 B08448.203;32542 B08448.165;34782 B08448.185;34811 B08448.166;33105 B08448.195;35\
    016 B08448.167;35256 B08448.186;35307 B08448.168;33108 B08448.200;35022 B08448.169;35263 B0844\
    8.187;35314 B08448.170;35461 B08448.196;35485 B08448.171;35524 B08448.188;35569 B08448.172"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07240 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (27821) 33554432, degreeTerms% "07240 1;0724\
    5 -1;16820 -1;17487 -1;19907 -1;20282 -1;19917 -1;20295 -1;23578 -1;23851 -1;24577 -2;2524\
    4 -2;27641 -2;28784 -2;27671 -2;28811 -2;32436 -2;32978 -2;32548 -1;34812 -1;35017 -1;3530\
    8 -1;35023 -1;35315 -1;35486 -1;35570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07245 B08448.140;16820 B08448.141;17487 B08448.142;19907 B08448.143;20282 B08448.144;19917 B08\
    448.145;20295 B08448.146;23578 B08448.147;23851 B08448.148;24577 B08448.149;25244 B08448.150;2\
    7641 B08448.151;28784 B08448.152;27671 B08448.153;28811 B08448.154;32436 B08448.155;32978 B084\
    48.156;24577 B08448.157;25244 B08448.158;27641 B08448.159;28784 B08448.160;27671 B08448.161;28\
    811 B08448.162;32436 B08448.163;32978 B08448.164;32548 B08448.165;34812 B08448.166;35017 B0844\
    8.167;35308 B08448.168;35023 B08448.169;35315 B08448.170;35486 B08448.171;35570 B08448.172"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07240 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-20261) 2097152, degreeTerms% "07240 1;0724\
    4 -1;17291 -1;17487 -1;20141 -1;20282 -1;20147 -1;20295 -1;23783 -1;23851 -1;25162 -2;2524\
    4 -2;28541 -2;28784 -2;28558 -2;28811 -2;32862 -2;32978 -2;34783 -1;34812 -1;35257 -1;3530\
    8 -1;35264 -1;35315 -1;35525 -1;35570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07244 B08448.140;17291 B08448.173;17487 B08448.142;20141 B08448.174;20282 B08448.144;20147 B08\
    448.175;20295 B08448.146;23783 B08448.176;23851 B08448.148;25162 B08448.177;25244 B08448.150;2\
    8541 B08448.178;28784 B08448.152;28558 B08448.179;28811 B08448.154;32862 B08448.180;32978 B084\
    48.156;25162 B08448.181;25244 B08448.158;28541 B08448.182;28784 B08448.160;28558 B08448.183;28\
    811 B08448.162;32862 B08448.184;32978 B08448.164;34783 B08448.185;34812 B08448.166;35257 B0844\
    8.186;35308 B08448.168;35264 B08448.187;35315 B08448.170;35525 B08448.188;35570 B08448.172"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07240 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (375767) 16777216, degreeTerms% "07240 1;0724\
    3 -1;18939 -1;19907 -1;20141 -1;20282 -1;23530 -1;23578 -1;23783 -1;23851 -1;27470 -2;2764\
    1 -2;28541 -2;28784 -2;32340 -2;32436 -2;32862 -2;32978 -2;33110 -1;35017 -1;35257 -1;3530\
    8 -1;35462 -1;35486 -1;35525 -1;35570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07243 B08448.140;18939 B08448.189;19907 B08448.143;20141 B08448.174;20282 B08448.144;23530 B08\
    448.190;23578 B08448.147;23783 B08448.176;23851 B08448.148;27470 B08448.191;27641 B08448.151;2\
    8541 B08448.178;28784 B08448.152;32340 B08448.192;32436 B08448.155;32862 B08448.180;32978 B084\
    48.156;27470 B08448.193;27641 B08448.159;28541 B08448.182;28784 B08448.160;32340 B08448.194;32\
    436 B08448.163;32862 B08448.184;32978 B08448.164;33110 B08448.195;35017 B08448.167;35257 B0844\
    8.186;35308 B08448.168;35462 B08448.196;35486 B08448.171;35525 B08448.188;35570 B08448.172"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07240 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1475873) 67108864, degreeTerms% "07240 1;07242 \
    -1;18947 -1;19917 -1;20147 -1;20295 -1;23530 -1;23578 -1;23783 -1;23851 -1;27491 -2;27671 -2;2\
    8558 -2;28811 -2;32340 -2;32436 -2;32862 -2;32978 -2;33115 -1;35023 -1;35264 -1;35315 -1;3546\
    2 -1;35486 -1;35525 -1;35570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07242 B08448.140;18947 B08448.197;19917 B08448.145;20147 B08448.175;20295 B08448.146;23530 B08\
    448.190;23578 B08448.147;23783 B08448.176;23851 B08448.148;27491 B08448.198;27671 B08448.153;2\
    8558 B08448.179;28811 B08448.154;32340 B08448.192;32436 B08448.155;32862 B08448.180;32978 B084\
    48.156;27491 B08448.199;27671 B08448.161;28558 B08448.183;28811 B08448.162;32340 B08448.194;32\
    436 B08448.163;32862 B08448.184;32978 B08448.164;33115 B08448.200;35023 B08448.169;35264 B0844\
    8.187;35315 B08448.170;35462 B08448.196;35486 B08448.171;35525 B08448.188;35570 B08448.172"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07240 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-627955) 67108864, degreeTerms% "07240 1;07241 -\
    1;22106 -1;24577 -1;25162 -1;25244 -1;27470 -1;27641 -1;28541 -1;28784 -1;27491 -1;27671 -1;28\
    558 -1;28811 -1;32340 -1;32436 -1;32862 -1;32978 -1;23625 -1;32548 -1;34783 -1;34812 -1;33110 \
    -1;35017 -1;35257 -1;35308 -1;33115 -1;35023 -1;35264 -1;35315 -1;35462 -1;35486 -1;35525 -1;3\
    5570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07241 B08448.201;22106 B08448.202;24577 B08448.149;25162 B08448.177;25244 B08448.150;27470 B08\
    448.191;27641 B08448.151;28541 B08448.178;28784 B08448.152;27491 B08448.198;27671 B08448.153;2\
    8558 B08448.179;28811 B08448.154;32340 B08448.192;32436 B08448.155;32862 B08448.180;32978 B084\
    48.156;23625 B08448.203;32548 B08448.165;34783 B08448.185;34812 B08448.166;33110 B08448.195;35\
    017 B08448.167;35257 B08448.186;35308 B08448.168;33115 B08448.200;35023 B08448.169;35264 B0844\
    8.187;35315 B08448.170;35462 B08448.196;35486 B08448.171;35525 B08448.188;35570 B08448.172"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-627955) 67108864, degreeTerms% "07240 1;07241 -\
    1;22106 -1;24577 -1;25162 -1;25244 -1;27470 -1;27641 -1;28541 -1;28784 -1;27491 -1;27671 -1;28\
    558 -1;28811 -1;32340 -1;32436 -1;32862 -1;32978 -1;23625 -1;32548 -1;34783 -1;34812 -1;33110 \
    -1;35017 -1;35257 -1;35308 -1;33115 -1;35023 -1;35264 -1;35315 -1;35462 -1;35486 -1;35525 -1;3\
    5570 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07246 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1047975) 33554432, degreeTerms% "07246 1;0\
    7251 -1;16821 -1;17488 -1;19909 -2;20296 -2;23580 -1;23852 -1;24562 -1;25246 -1;27645 -2;2\
    8796 -2;32437 -1;32979 -1;24578 -1;25254 -1;27662 -2;28813 -2;32444 -1;32987 -1;32524 -1;3\
    4813 -1;35024 -2;35316 -2;35487 -1;35571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07251 B08448.140;16821 B08448.141;17488 B08448.142;19909 B08448.143;20296 B08448.144;19909 B08\
    448.145;20296 B08448.146;23580 B08448.147;23852 B08448.148;24562 B08448.149;25246 B08448.150;2\
    7645 B08448.151;28796 B08448.152;27645 B08448.153;28796 B08448.154;32437 B08448.155;32979 B084\
    48.156;24578 B08448.157;25254 B08448.158;27662 B08448.159;28813 B08448.160;27662 B08448.161;28\
    813 B08448.162;32444 B08448.163;32987 B08448.164;32524 B08448.165;34813 B08448.166;35024 B0844\
    8.167;35316 B08448.168;35024 B08448.169;35316 B08448.170;35487 B08448.171;35571 B08448.172"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07246 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3352979) 67108864, degreeTerms% "07246 1;0\
    7250 -1;17292 -1;17488 -1;20148 -2;20296 -2;23784 -1;23852 -1;25164 -1;25246 -1;28543 -2;2\
    8796 -2;32863 -1;32979 -1;25171 -1;25254 -1;28560 -2;28813 -2;32871 -1;32987 -1;34784 -1;3\
    4813 -1;35265 -2;35316 -2;35526 -1;35571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07250 B08448.140;17292 B08448.173;17488 B08448.142;20148 B08448.174;20296 B08448.144;20148 B08\
    448.175;20296 B08448.146;23784 B08448.176;23852 B08448.148;25164 B08448.177;25246 B08448.150;2\
    8543 B08448.178;28796 B08448.152;28543 B08448.179;28796 B08448.154;32863 B08448.180;32979 B084\
    48.156;25171 B08448.181;25254 B08448.158;28560 B08448.182;28813 B08448.160;28560 B08448.183;28\
    813 B08448.162;32871 B08448.184;32987 B08448.164;34784 B08448.185;34813 B08448.166;35265 B0844\
    8.186;35316 B08448.168;35265 B08448.187;35316 B08448.170;35526 B08448.188;35571 B08448.172"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07246 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (62993) 16777216, degreeTerms% "07246 1;0724\
    9 -1;18953 -1;19909 -1;20148 -1;20296 -1;23533 -1;23580 -1;23784 -1;23852 -1;27474 -1;2764\
    5 -1;28543 -1;28796 -1;32341 -1;32437 -1;32863 -1;32979 -1;27482 -1;27662 -1;28560 -1;2881\
    3 -1;32348 -1;32444 -1;32871 -1;32987 -1;33085 -1;35024 -1;35265 -1;35316 -1;35463 -1;3548\
    7 -1;35526 -1;35571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07249 B08448.204;18953 B08448.189;19909 B08448.143;20148 B08448.174;20296 B08448.144;23533 B08\
    448.190;23580 B08448.147;23784 B08448.176;23852 B08448.148;27474 B08448.191;27645 B08448.151;2\
    8543 B08448.178;28796 B08448.152;32341 B08448.192;32437 B08448.155;32863 B08448.180;32979 B084\
    48.156;27482 B08448.193;27662 B08448.159;28560 B08448.182;28813 B08448.160;32348 B08448.194;32\
    444 B08448.163;32871 B08448.184;32987 B08448.164;33085 B08448.195;35024 B08448.167;35265 B0844\
    8.186;35316 B08448.168;35463 B08448.196;35487 B08448.171;35526 B08448.188;35571 B08448.172"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (62993) 16777216, degreeTerms% "07246 1;0724\
    9 -1;18953 -1;19909 -1;20148 -1;20296 -1;23533 -1;23580 -1;23784 -1;23852 -1;27474 -1;2764\
    5 -1;28543 -1;28796 -1;32341 -1;32437 -1;32863 -1;32979 -1;27482 -1;27662 -1;28560 -1;2881\
    3 -1;32348 -1;32444 -1;32871 -1;32987 -1;33085 -1;35024 -1;35265 -1;35316 -1;35463 -1;3548\
    7 -1;35526 -1;35571 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07246 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2251309) 67108864, degreeTerms% "07246 1;0\
    7248 -1;22079 -1;24562 -1;25164 -1;25246 -1;27474 -2;27645 -2;28543 -2;28796 -2;32341 -1;3\
    2437 -1;32863 -1;32979 -1;23611 -1;32524 -1;34784 -1;34813 -1;33085 -2;35024 -2;35265 -2;3\
    5316 -2;35463 -1;35487 -1;35526 -1;35571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07248 B08448.140;22079 B08448.202;24562 B08448.149;25164 B08448.177;25246 B08448.150;27474 B08\
    448.191;27645 B08448.151;28543 B08448.178;28796 B08448.152;27474 B08448.198;27645 B08448.153;2\
    8543 B08448.179;28796 B08448.154;32341 B08448.192;32437 B08448.155;32863 B08448.180;32979 B084\
    48.156;23611 B08448.203;32524 B08448.165;34784 B08448.185;34813 B08448.166;33085 B08448.195;35\
    024 B08448.167;35265 B08448.186;35316 B08448.168;33085 B08448.200;35024 B08448.169;35265 B0844\
    8.187;35316 B08448.170;35463 B08448.196;35487 B08448.171;35526 B08448.188;35571 B08448.172"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07246 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3886521) 67108864, degreeTerms% "07246 1;0\
    7247 -1;22097 -1;24578 -1;25171 -1;25254 -1;27482 -2;27662 -2;28560 -2;28813 -2;32348 -1;3\
    2444 -1;32871 -1;32987 -1;23611 -1;32524 -1;34784 -1;34813 -1;33085 -2;35024 -2;35265 -2;3\
    5316 -2;35463 -1;35487 -1;35526 -1;35571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07247 B08448.140;22097 B08448.205;24578 B08448.157;25171 B08448.181;25254 B08448.158;27482 B08\
    448.193;27662 B08448.159;28560 B08448.182;28813 B08448.160;27482 B08448.199;27662 B08448.161;2\
    8560 B08448.183;28813 B08448.162;32348 B08448.194;32444 B08448.163;32871 B08448.184;32987 B084\
    48.164;23611 B08448.203;32524 B08448.165;34784 B08448.185;34813 B08448.166;33085 B08448.195;35\
    024 B08448.167;35265 B08448.186;35316 B08448.168;33085 B08448.200;35024 B08448.169;35265 B0844\
    8.187;35316 B08448.170;35463 B08448.196;35487 B08448.171;35526 B08448.188;35571 B08448.172"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08608


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07252 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-777685) 16777216, degreeTerms% "07252 1;07256 -\
    1;16822 -1;17489 -1;19910 -2;20297 -2;23581 -1;23853 -1;24564 -2;25248 -2;27647 -4;28798 -4;32\
    438 -2;32980 -2;32527 -1;34814 -1;35025 -2;35317 -2;35488 -1;35572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07256 B08448.140;16822 B08448.141;17489 B08448.142;19910 B08448.143;20297 B08448.144;19910 B08\
    448.145;20297 B08448.146;23581 B08448.147;23853 B08448.148;24564 B08448.149;25248 B08448.150;2\
    7647 B08448.151;28798 B08448.152;27647 B08448.153;28798 B08448.154;32438 B08448.155;32980 B084\
    48.156;24564 B08448.157;25248 B08448.158;27647 B08448.159;28798 B08448.160;27647 B08448.161;28\
    798 B08448.162;32438 B08448.163;32980 B08448.164;32527 B08448.165;34814 B08448.166;35025 B0844\
    8.167;35317 B08448.168;35025 B08448.169;35317 B08448.170;35488 B08448.171;35572 B08448.172"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07252 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-884127) 33554432, degreeTerms% "07252 1;07255 -\
    1;17293 -1;17489 -1;20149 -2;20297 -2;23785 -1;23853 -1;25165 -2;25248 -2;28545 -4;28798 -4;32\
    864 -2;32980 -2;34785 -1;34814 -1;35266 -2;35317 -2;35527 -1;35572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07255 B08448.140;17293 B08448.173;17489 B08448.142;20149 B08448.174;20297 B08448.144;20149 B08\
    448.175;20297 B08448.146;23785 B08448.176;23853 B08448.148;25165 B08448.177;25248 B08448.150;2\
    8545 B08448.178;28798 B08448.152;28545 B08448.179;28798 B08448.154;32864 B08448.180;32980 B084\
    48.156;25165 B08448.181;25248 B08448.158;28545 B08448.182;28798 B08448.160;28545 B08448.183;28\
    798 B08448.162;32864 B08448.184;32980 B08448.164;34785 B08448.185;34814 B08448.166;35266 B0844\
    8.186;35317 B08448.168;35266 B08448.187;35317 B08448.170;35527 B08448.188;35572 B08448.172"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07252 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (369193) 33554432, degreeTerms% "07252 1;0725\
    4 -1;18954 -1;19910 -1;20149 -1;20297 -1;23534 -1;23581 -1;23785 -1;23853 -1;27475 -2;2764\
    7 -2;28545 -2;28798 -2;32342 -2;32438 -2;32864 -2;32980 -2;33088 -1;35025 -1;35266 -1;3531\
    7 -1;35464 -1;35488 -1;35527 -1;35572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07254 B08448.204;18954 B08448.189;19910 B08448.143;20149 B08448.174;20297 B08448.144;23534 B08\
    448.190;23581 B08448.147;23785 B08448.176;23853 B08448.148;27475 B08448.191;27647 B08448.151;2\
    8545 B08448.178;28798 B08448.152;32342 B08448.192;32438 B08448.155;32864 B08448.180;32980 B084\
    48.156;27475 B08448.193;27647 B08448.159;28545 B08448.182;28798 B08448.160;32342 B08448.194;32\
    438 B08448.163;32864 B08448.184;32980 B08448.164;33088 B08448.195;35025 B08448.167;35266 B0844\
    8.186;35317 B08448.168;35464 B08448.196;35488 B08448.171;35527 B08448.188;35572 B08448.172"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (369193) 33554432, degreeTerms% "07252 1;0725\
    4 -1;18954 -1;19910 -1;20149 -1;20297 -1;23534 -1;23581 -1;23785 -1;23853 -1;27475 -2;2764\
    7 -2;28545 -2;28798 -2;32342 -2;32438 -2;32864 -2;32980 -2;33088 -1;35025 -1;35266 -1;3531\
    7 -1;35464 -1;35488 -1;35527 -1;35572 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07252 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2409785) 33554432, degreeTerms% "07252 1;07253 \
    -1;22082 -1;24564 -1;25165 -1;25248 -1;27475 -2;27647 -2;28545 -2;28798 -2;32342 -1;32438 -1;3\
    2864 -1;32980 -1;23613 -1;32527 -1;34785 -1;34814 -1;33088 -2;35025 -2;35266 -2;35317 -2;3546\
    4 -1;35488 -1;35527 -1;35572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07253 B08448.201;22082 B08448.202;24564 B08448.149;25165 B08448.177;25248 B08448.150;27475 B08\
    448.191;27647 B08448.151;28545 B08448.178;28798 B08448.152;27475 B08448.198;27647 B08448.153;2\
    8545 B08448.179;28798 B08448.154;32342 B08448.192;32438 B08448.155;32864 B08448.180;32980 B084\
    48.156;23613 B08448.203;32527 B08448.165;34785 B08448.185;34814 B08448.166;33088 B08448.195;35\
    025 B08448.167;35266 B08448.186;35317 B08448.168;33088 B08448.200;35025 B08448.169;35266 B0844\
    8.187;35317 B08448.170;35464 B08448.196;35488 B08448.171;35527 B08448.188;35572 B08448.172"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2409785) 33554432, degreeTerms% "07252 1;07253 \
    -1;22082 -1;24564 -1;25165 -1;25248 -1;27475 -2;27647 -2;28545 -2;28798 -2;32342 -1;32438 -1;3\
    2864 -1;32980 -1;23613 -1;32527 -1;34785 -1;34814 -1;33088 -2;35025 -2;35266 -2;35317 -2;3546\
    4 -1;35488 -1;35527 -1;35572 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07257 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3515859) 33554432, degreeTerms% "07257 1;07262 \
    -1;16824 -1;17490 -1;19913 -2;20299 -2;23582 -1;23855 -1;24566 -1;25249 -1;27651 -2;28800 -2;3\
    2439 -1;32982 -1;24582 -1;25256 -1;27667 -2;28816 -2;32446 -1;32990 -1;32526 -1;34818 -1;3502\
    9 -2;35322 -2;35491 -1;35573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07262 B08448.140;16824 B08448.141;17490 B08448.142;19913 B08448.143;20299 B08448.144;19913 B08\
    448.145;20299 B08448.146;23582 B08448.147;23855 B08448.148;24566 B08448.149;25249 B08448.150;2\
    7651 B08448.151;28800 B08448.152;27651 B08448.153;28800 B08448.154;32439 B08448.155;32982 B084\
    48.156;24582 B08448.157;25256 B08448.158;27667 B08448.159;28816 B08448.160;27667 B08448.161;28\
    816 B08448.162;32446 B08448.163;32990 B08448.164;32526 B08448.165;34818 B08448.166;35029 B0844\
    8.167;35322 B08448.168;35029 B08448.169;35322 B08448.170;35491 B08448.171;35573 B08448.172"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07257 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2413609) 33554432, degreeTerms% "07257 1;07261 \
    -1;17281 -1;17490 -1;20151 -2;20299 -2;23787 -1;23855 -1;25166 -1;25249 -1;28547 -2;28800 -2;3\
    2866 -1;32982 -1;25174 -1;25256 -1;28563 -2;28816 -2;32874 -1;32990 -1;34787 -1;34818 -1;3527\
    1 -2;35322 -2;35528 -1;35573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07261 B08448.140;17281 B08448.173;17490 B08448.142;20151 B08448.174;20299 B08448.144;20151 B08\
    448.175;20299 B08448.146;23787 B08448.176;23855 B08448.148;25166 B08448.177;25249 B08448.150;2\
    8547 B08448.178;28800 B08448.152;28547 B08448.179;28800 B08448.154;32866 B08448.180;32982 B084\
    48.156;25174 B08448.181;25256 B08448.158;28563 B08448.182;28816 B08448.160;28563 B08448.183;28\
    816 B08448.162;32874 B08448.184;32990 B08448.164;34787 B08448.185;34818 B08448.166;35271 B0844\
    8.186;35322 B08448.168;35271 B08448.187;35322 B08448.170;35528 B08448.188;35573 B08448.172"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07257 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (360021) 67108864, degreeTerms% "07257 1;0726\
    0 -1;18956 -1;19913 -1;20151 -1;20299 -1;23535 -1;23582 -1;23787 -1;23855 -1;27479 -1;2765\
    1 -1;28547 -1;28800 -1;32343 -1;32439 -1;32866 -1;32982 -1;27487 -1;27667 -1;28563 -1;2881\
    6 -1;32350 -1;32446 -1;32874 -1;32990 -1;33087 -1;35029 -1;35271 -1;35322 -1;35467 -1;3549\
    1 -1;35528 -1;35573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07260 B08448.204;18956 B08448.189;19913 B08448.143;20151 B08448.174;20299 B08448.144;23535 B08\
    448.190;23582 B08448.147;23787 B08448.176;23855 B08448.148;27479 B08448.191;27651 B08448.151;2\
    8547 B08448.178;28800 B08448.152;32343 B08448.192;32439 B08448.155;32866 B08448.180;32982 B084\
    48.156;27487 B08448.193;27667 B08448.159;28563 B08448.182;28816 B08448.160;32350 B08448.194;32\
    446 B08448.163;32874 B08448.184;32990 B08448.164;33087 B08448.195;35029 B08448.167;35271 B0844\
    8.186;35322 B08448.168;35467 B08448.196;35491 B08448.171;35528 B08448.188;35573 B08448.172"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (360021) 67108864, degreeTerms% "07257 1;0726\
    0 -1;18956 -1;19913 -1;20151 -1;20299 -1;23535 -1;23582 -1;23787 -1;23855 -1;27479 -1;2765\
    1 -1;28547 -1;28800 -1;32343 -1;32439 -1;32866 -1;32982 -1;27487 -1;27667 -1;28563 -1;2881\
    6 -1;32350 -1;32446 -1;32874 -1;32990 -1;33087 -1;35029 -1;35271 -1;35322 -1;35467 -1;3549\
    1 -1;35528 -1;35573 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07257 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-828431) 8388608, degreeTerms% "07257 1;07259 -\
    1;22080 -1;24566 -1;25166 -1;25249 -1;27479 -2;27651 -2;28547 -2;28800 -2;32343 -1;32439 -1;32\
    866 -1;32982 -1;23612 -1;32526 -1;34787 -1;34818 -1;33087 -2;35029 -2;35271 -2;35322 -2;35467 \
    -1;35491 -1;35528 -1;35573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07259 B08448.140;22080 B08448.202;24566 B08448.149;25166 B08448.177;25249 B08448.150;27479 B08\
    448.191;27651 B08448.151;28547 B08448.178;28800 B08448.152;27479 B08448.198;27651 B08448.153;2\
    8547 B08448.179;28800 B08448.154;32343 B08448.192;32439 B08448.155;32866 B08448.180;32982 B084\
    48.156;23612 B08448.203;32526 B08448.165;34787 B08448.185;34818 B08448.166;33087 B08448.195;35\
    029 B08448.167;35271 B08448.186;35322 B08448.168;33087 B08448.200;35029 B08448.169;35271 B0844\
    8.187;35322 B08448.170;35467 B08448.196;35491 B08448.171;35528 B08448.188;35573 B08448.172"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07257 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-222997) 16777216, degreeTerms% "07257 1;07258 \
    -1;22098 -1;24582 -1;25174 -1;25256 -1;27487 -2;27667 -2;28563 -2;28816 -2;32350 -1;32446 -1;3\
    2874 -1;32990 -1;23612 -1;32526 -1;34787 -1;34818 -1;33087 -2;35029 -2;35271 -2;35322 -2;3546\
    7 -1;35491 -1;35528 -1;35573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07258 B08448.140;22098 B08448.205;24582 B08448.157;25174 B08448.181;25256 B08448.158;27487 B08\
    448.193;27667 B08448.159;28563 B08448.182;28816 B08448.160;27487 B08448.199;27667 B08448.161;2\
    8563 B08448.183;28816 B08448.162;32350 B08448.194;32446 B08448.163;32874 B08448.184;32990 B084\
    48.164;23612 B08448.203;32526 B08448.165;34787 B08448.185;34818 B08448.166;33087 B08448.195;35\
    029 B08448.167;35271 B08448.186;35322 B08448.168;33087 B08448.200;35029 B08448.169;35271 B0844\
    8.187;35322 B08448.170;35467 B08448.196;35491 B08448.171;35528 B08448.188;35573 B08448.172"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07263 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-982737) 33554432, degreeTerms% "07263 1;07268 \
    -1;16825 -1;17491 -1;19914 -2;20300 -2;23583 -1;23856 -1;24568 -1;25251 -1;27652 -2;28801 -2;3\
    2440 -1;32983 -1;24580 -1;25255 -1;27666 -2;28815 -2;32445 -1;32989 -1;32529 -1;34819 -1;3503\
    0 -2;35323 -2;35492 -1;35574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07268 B08448.140;16825 B08448.141;17491 B08448.142;19914 B08448.143;20300 B08448.144;19914 B08\
    448.145;20300 B08448.146;23583 B08448.147;23856 B08448.148;24568 B08448.149;25251 B08448.150;2\
    7652 B08448.151;28801 B08448.152;27652 B08448.153;28801 B08448.154;32440 B08448.155;32983 B084\
    48.156;24580 B08448.157;25255 B08448.158;27666 B08448.159;28815 B08448.160;27666 B08448.161;28\
    815 B08448.162;32445 B08448.163;32989 B08448.164;32529 B08448.165;34819 B08448.166;35030 B0844\
    8.167;35323 B08448.168;35030 B08448.169;35323 B08448.170;35492 B08448.171;35574 B08448.172"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07263 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3778833) 67108864, degreeTerms% "07263 1;0\
    7267 -1;17282 -1;17491 -1;20152 -2;20300 -2;23788 -1;23856 -1;25168 -1;25251 -1;28548 -2;2\
    8801 -2;32867 -1;32983 -1;25172 -1;25255 -1;28562 -2;28815 -2;32873 -1;32989 -1;34788 -1;3\
    4819 -1;35272 -2;35323 -2;35529 -1;35574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07267 B08448.140;17282 B08448.206;17491 B08448.142;20152 B08448.174;20300 B08448.144;20152 B08\
    448.175;20300 B08448.146;23788 B08448.176;23856 B08448.148;25168 B08448.177;25251 B08448.150;2\
    8548 B08448.178;28801 B08448.152;28548 B08448.179;28801 B08448.154;32867 B08448.180;32983 B084\
    48.156;25172 B08448.181;25255 B08448.158;28562 B08448.182;28815 B08448.160;28562 B08448.183;28\
    815 B08448.162;32873 B08448.184;32989 B08448.164;34788 B08448.185;34819 B08448.166;35272 B0844\
    8.186;35323 B08448.168;35272 B08448.187;35323 B08448.170;35529 B08448.188;35574 B08448.172"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07263 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-112295) 4194304, degreeTerms% "07263 1;07266 -\
    1;18957 -1;19914 -1;20152 -1;20300 -1;23536 -1;23583 -1;23788 -1;23856 -1;27480 -1;27652 -1;28\
    548 -1;28801 -1;32344 -1;32440 -1;32867 -1;32983 -1;27486 -1;27666 -1;28562 -1;28815 -1;32349 \
    -1;32445 -1;32873 -1;32989 -1;33090 -1;35030 -1;35272 -1;35323 -1;35468 -1;35492 -1;35529 -1;3\
    5574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07266 B08448.204;18957 B08448.189;19914 B08448.143;20152 B08448.174;20300 B08448.144;23536 B08\
    448.190;23583 B08448.147;23788 B08448.176;23856 B08448.148;27480 B08448.191;27652 B08448.151;2\
    8548 B08448.178;28801 B08448.152;32344 B08448.192;32440 B08448.155;32867 B08448.180;32983 B084\
    48.156;27486 B08448.193;27666 B08448.159;28562 B08448.182;28815 B08448.160;32349 B08448.194;32\
    445 B08448.163;32873 B08448.184;32989 B08448.164;33090 B08448.195;35030 B08448.167;35272 B0844\
    8.186;35323 B08448.168;35468 B08448.196;35492 B08448.171;35529 B08448.188;35574 B08448.172"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-112295) 4194304, degreeTerms% "07263 1;07266 -\
    1;18957 -1;19914 -1;20152 -1;20300 -1;23536 -1;23583 -1;23788 -1;23856 -1;27480 -1;27652 -1;28\
    548 -1;28801 -1;32344 -1;32440 -1;32867 -1;32983 -1;27486 -1;27666 -1;28562 -1;28815 -1;32349 \
    -1;32445 -1;32873 -1;32989 -1;33090 -1;35030 -1;35272 -1;35323 -1;35468 -1;35492 -1;35529 -1;3\
    5574 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08624


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07263 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5700771) 67108864, degreeTerms% "07263 1;07265 \
    -1;22083 -1;24568 -1;25168 -1;25251 -1;27480 -2;27652 -2;28548 -2;28801 -2;32344 -1;32440 -1;3\
    2867 -1;32983 -1;23614 -1;32529 -1;34788 -1;34819 -1;33090 -2;35030 -2;35272 -2;35323 -2;3546\
    8 -1;35492 -1;35529 -1;35574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07265 B08448.140;22083 B08448.202;24568 B08448.149;25168 B08448.177;25251 B08448.150;27480 B08\
    448.191;27652 B08448.151;28548 B08448.178;28801 B08448.152;27480 B08448.198;27652 B08448.153;2\
    8548 B08448.179;28801 B08448.154;32344 B08448.192;32440 B08448.155;32867 B08448.180;32983 B084\
    48.156;23614 B08448.203;32529 B08448.165;34788 B08448.185;34819 B08448.166;33090 B08448.195;35\
    030 B08448.167;35272 B08448.186;35323 B08448.168;33090 B08448.200;35030 B08448.169;35272 B0844\
    8.187;35323 B08448.170;35468 B08448.196;35492 B08448.171;35529 B08448.188;35574 B08448.172"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07263 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-5440939) 67108864, degreeTerms% "07263 1;07264 \
    -1;22088 -1;24580 -1;25172 -1;25255 -1;27486 -2;27666 -2;28562 -2;28815 -2;32349 -1;32445 -1;3\
    2873 -1;32989 -1;23614 -1;32529 -1;34788 -1;34819 -1;33090 -2;35030 -2;35272 -2;35323 -2;3546\
    8 -1;35492 -1;35529 -1;35574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07264 B08448.140;22088 B08448.205;24580 B08448.157;25172 B08448.181;25255 B08448.158;27486 B08\
    448.193;27666 B08448.159;28562 B08448.182;28815 B08448.160;27486 B08448.199;27666 B08448.161;2\
    8562 B08448.183;28815 B08448.162;32349 B08448.194;32445 B08448.163;32873 B08448.184;32989 B084\
    48.164;23614 B08448.203;32529 B08448.165;34788 B08448.185;34819 B08448.166;33090 B08448.195;35\
    030 B08448.167;35272 B08448.186;35323 B08448.168;33090 B08448.200;35030 B08448.169;35272 B0844\
    8.187;35323 B08448.170;35468 B08448.196;35492 B08448.171;35529 B08448.188;35574 B08448.172"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07269 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-773247) 67108864, degreeTerms% "07269 1;07274 -\
    1;16826 -1;17492 -1;19912 -2;20302 -2;23584 -1;23858 -1;24569 -1;25252 -1;27650 -2;28803 -2;32\
    443 -1;32986 -1;24583 -1;25257 -1;27665 -2;28818 -2;32449 -1;32993 -1;32532 -1;34820 -1;35031 \
    -2;35324 -2;35493 -1;35575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07274 B08448.140;16826 B08448.141;17492 B08448.142;19912 B08448.143;20302 B08448.144;19912 B08\
    448.145;20302 B08448.146;23584 B08448.147;23858 B08448.148;24569 B08448.149;25252 B08448.150;2\
    7650 B08448.151;28803 B08448.152;27650 B08448.153;28803 B08448.154;32443 B08448.155;32986 B084\
    48.156;24583 B08448.157;25257 B08448.158;27665 B08448.159;28818 B08448.160;27665 B08448.161;28\
    818 B08448.162;32449 B08448.163;32993 B08448.164;32532 B08448.165;34820 B08448.166;35031 B0844\
    8.167;35324 B08448.168;35031 B08448.169;35324 B08448.170;35493 B08448.171;35575 B08448.172"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07269 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-69771) 16777216, degreeTerms% "07269 1;0727\
    3 -1;17294 -1;17492 -1;20154 -2;20302 -2;23790 -1;23858 -1;25169 -1;25252 -1;28550 -2;2880\
    3 -2;32870 -1;32986 -1;25175 -1;25257 -1;28565 -2;28818 -2;32877 -1;32993 -1;34789 -1;3482\
    0 -1;35273 -2;35324 -2;35530 -1;35575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07273 B08448.140;17294 B08448.173;17492 B08448.142;20154 B08448.174;20302 B08448.144;20154 B08\
    448.175;20302 B08448.146;23790 B08448.176;23858 B08448.148;25169 B08448.177;25252 B08448.150;2\
    8550 B08448.178;28803 B08448.152;28550 B08448.179;28803 B08448.154;32870 B08448.180;32986 B084\
    48.156;25175 B08448.181;25257 B08448.158;28565 B08448.182;28818 B08448.160;28565 B08448.183;28\
    818 B08448.162;32877 B08448.184;32993 B08448.164;34789 B08448.185;34820 B08448.166;35273 B0844\
    8.186;35324 B08448.168;35273 B08448.187;35324 B08448.170;35530 B08448.188;35575 B08448.172"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07269 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-162173) 33554432, degreeTerms% "07269 1;07272 -\
    1;18946 -1;19912 -1;20154 -1;20302 -1;23537 -1;23584 -1;23790 -1;23858 -1;27478 -1;27650 -1;28\
    550 -1;28803 -1;32347 -1;32443 -1;32870 -1;32986 -1;27485 -1;27665 -1;28565 -1;28818 -1;32353 \
    -1;32449 -1;32877 -1;32993 -1;33092 -1;35031 -1;35273 -1;35324 -1;35469 -1;35493 -1;35530 -1;3\
    5575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07272 B08448.204;18946 B08448.189;19912 B08448.143;20154 B08448.174;20302 B08448.144;23537 B08\
    448.190;23584 B08448.147;23790 B08448.176;23858 B08448.148;27478 B08448.191;27650 B08448.151;2\
    8550 B08448.178;28803 B08448.152;32347 B08448.192;32443 B08448.155;32870 B08448.180;32986 B084\
    48.156;27485 B08448.193;27665 B08448.159;28565 B08448.182;28818 B08448.160;32353 B08448.194;32\
    449 B08448.163;32877 B08448.184;32993 B08448.164;33092 B08448.195;35031 B08448.167;35273 B0844\
    8.186;35324 B08448.168;35469 B08448.196;35493 B08448.171;35530 B08448.188;35575 B08448.172"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-162173) 33554432, degreeTerms% "07269 1;07272 -\
    1;18946 -1;19912 -1;20154 -1;20302 -1;23537 -1;23584 -1;23790 -1;23858 -1;27478 -1;27650 -1;28\
    550 -1;28803 -1;32347 -1;32443 -1;32870 -1;32986 -1;27485 -1;27665 -1;28565 -1;28818 -1;32353 \
    -1;32449 -1;32877 -1;32993 -1;33092 -1;35031 -1;35273 -1;35324 -1;35469 -1;35493 -1;35530 -1;3\
    5575 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07269 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-869423) 67108864, degreeTerms% "07269 1;07271 -\
    1;22085 -1;24569 -1;25169 -1;25252 -1;27478 -2;27650 -2;28550 -2;28803 -2;32347 -1;32443 -1;32\
    870 -1;32986 -1;23616 -1;32532 -1;34789 -1;34820 -1;33092 -2;35031 -2;35273 -2;35324 -2;35469 \
    -1;35493 -1;35530 -1;35575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07271 B08448.140;22085 B08448.202;24569 B08448.149;25169 B08448.177;25252 B08448.150;27478 B08\
    448.191;27650 B08448.151;28550 B08448.178;28803 B08448.152;27478 B08448.198;27650 B08448.153;2\
    8550 B08448.179;28803 B08448.154;32347 B08448.192;32443 B08448.155;32870 B08448.180;32986 B084\
    48.156;23616 B08448.203;32532 B08448.165;34789 B08448.185;34820 B08448.166;33092 B08448.195;35\
    031 B08448.167;35273 B08448.186;35324 B08448.168;33092 B08448.200;35031 B08448.169;35273 B0844\
    8.187;35324 B08448.170;35469 B08448.196;35493 B08448.171;35530 B08448.188;35575 B08448.172"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07269 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-898745) 67108864, degreeTerms% "07269 1;07270 -\
    1;22100 -1;24583 -1;25175 -1;25257 -1;27485 -2;27665 -2;28565 -2;28818 -2;32353 -1;32449 -1;32\
    877 -1;32993 -1;23616 -1;32532 -1;34789 -1;34820 -1;33092 -2;35031 -2;35273 -2;35324 -2;35469 \
    -1;35493 -1;35530 -1;35575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07270 B08448.140;22100 B08448.205;24583 B08448.157;25175 B08448.181;25257 B08448.158;27485 B08\
    448.193;27665 B08448.159;28565 B08448.182;28818 B08448.160;27485 B08448.199;27665 B08448.161;2\
    8565 B08448.183;28818 B08448.162;32353 B08448.194;32449 B08448.163;32877 B08448.184;32993 B084\
    48.164;23616 B08448.203;32532 B08448.165;34789 B08448.185;34820 B08448.166;33092 B08448.195;35\
    031 B08448.167;35273 B08448.186;35324 B08448.168;33092 B08448.200;35031 B08448.169;35273 B0844\
    8.187;35324 B08448.170;35469 B08448.196;35493 B08448.171;35530 B08448.188;35575 B08448.172"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07275 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-7676901) 67108864, degreeTerms% "07275 1;07280 \
    -1;16830 -1;17493 -1;19923 -2;20307 -2;23585 -1;23863 -1;24589 -1;25259 -1;27684 -2;28826 -2;3\
    2450 -1;33000 -1;24596 -1;25264 -1;27687 -2;28831 -2;32455 -1;33005 -1;32540 -1;34830 -1;3504\
    1 -2;35339 -2;35494 -1;35576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07280 B08448.140;16830 B08448.141;17493 B08448.142;19923 B08448.143;20307 B08448.144;19923 B08\
    448.145;20307 B08448.146;23585 B08448.147;23863 B08448.148;24589 B08448.149;25259 B08448.150;2\
    7684 B08448.151;28826 B08448.152;27684 B08448.153;28826 B08448.154;32450 B08448.155;33000 B084\
    48.156;24596 B08448.157;25264 B08448.158;27687 B08448.159;28831 B08448.160;27687 B08448.161;28\
    831 B08448.162;32455 B08448.163;33005 B08448.164;32540 B08448.165;34830 B08448.166;35041 B0844\
    8.167;35339 B08448.168;35041 B08448.169;35339 B08448.170;35494 B08448.171;35576 B08448.172"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07275 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-5312651) 67108864, degreeTerms% "07275 1;07279 \
    -1;17277 -1;17493 -1;20159 -2;20307 -2;23795 -1;23863 -1;25177 -1;25259 -1;28573 -2;28826 -2;3\
    2884 -1;33000 -1;25186 -1;25264 -1;28578 -2;28831 -2;32889 -1;33005 -1;34793 -1;34830 -1;3528\
    8 -2;35339 -2;35531 -1;35576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07279 B08448.140;17277 B08448.173;17493 B08448.142;20159 B08448.174;20307 B08448.144;20159 B08\
    448.175;20307 B08448.146;23795 B08448.176;23863 B08448.148;25177 B08448.177;25259 B08448.150;2\
    8573 B08448.178;28826 B08448.152;28573 B08448.179;28826 B08448.154;32884 B08448.180;33000 B084\
    48.156;25186 B08448.181;25264 B08448.158;28578 B08448.182;28831 B08448.160;28578 B08448.183;28\
    831 B08448.162;32889 B08448.184;33005 B08448.164;34793 B08448.185;34830 B08448.166;35288 B0844\
    8.186;35339 B08448.168;35288 B08448.187;35339 B08448.170;35531 B08448.188;35576 B08448.172"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07275 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (652573) 16777216, degreeTerms% "07275 1;07278 -\
    1;18960 -1;19923 -1;20159 -1;20307 -1;23539 -1;23585 -1;23795 -1;23863 -1;27504 -1;27684 -1;28\
    573 -1;28826 -1;32354 -1;32450 -1;32884 -1;33000 -1;27507 -1;27687 -1;28578 -1;28831 -1;32359 \
    -1;32455 -1;32889 -1;33005 -1;33103 -1;35041 -1;35288 -1;35339 -1;35470 -1;35494 -1;35531 -1;3\
    5576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07278 B08448.204;18960 B08448.189;19923 B08448.143;20159 B08448.174;20307 B08448.144;23539 B08\
    448.190;23585 B08448.147;23795 B08448.176;23863 B08448.148;27504 B08448.191;27684 B08448.151;2\
    8573 B08448.178;28826 B08448.152;32354 B08448.192;32450 B08448.155;32884 B08448.180;33000 B084\
    48.156;27507 B08448.193;27687 B08448.159;28578 B08448.182;28831 B08448.160;32359 B08448.194;32\
    455 B08448.163;32889 B08448.184;33005 B08448.164;33103 B08448.195;35041 B08448.167;35288 B0844\
    8.186;35339 B08448.168;35470 B08448.196;35494 B08448.171;35531 B08448.188;35576 B08448.172"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (652573) 16777216, degreeTerms% "07275 1;07278 -\
    1;18960 -1;19923 -1;20159 -1;20307 -1;23539 -1;23585 -1;23795 -1;23863 -1;27504 -1;27684 -1;28\
    573 -1;28826 -1;32354 -1;32450 -1;32884 -1;33000 -1;27507 -1;27687 -1;28578 -1;28831 -1;32359 \
    -1;32455 -1;32889 -1;33005 -1;33103 -1;35041 -1;35288 -1;35339 -1;35470 -1;35494 -1;35531 -1;3\
    5576 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07275 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-4492169) 67108864, degreeTerms% "07275 1;0\
    7277 -1;22086 -1;24589 -1;25177 -1;25259 -1;27504 -2;27684 -2;28573 -2;28826 -2;32354 -1;3\
    2450 -1;32884 -1;33000 -1;23617 -1;32540 -1;34793 -1;34830 -1;33103 -2;35041 -2;35288 -2;3\
    5339 -2;35470 -1;35494 -1;35531 -1;35576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07277 B08448.140;22086 B08448.202;24589 B08448.149;25177 B08448.177;25259 B08448.150;27504 B08\
    448.191;27684 B08448.151;28573 B08448.178;28826 B08448.152;27504 B08448.198;27684 B08448.153;2\
    8573 B08448.179;28826 B08448.154;32354 B08448.192;32450 B08448.155;32884 B08448.180;33000 B084\
    48.156;23617 B08448.203;32540 B08448.165;34793 B08448.185;34830 B08448.166;33103 B08448.195;35\
    041 B08448.167;35288 B08448.186;35339 B08448.168;33103 B08448.200;35041 B08448.169;35288 B0844\
    8.187;35339 B08448.170;35470 B08448.196;35494 B08448.171;35531 B08448.188;35576 B08448.172"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07275 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5184577) 67108864, degreeTerms% "07275 1;0\
    7276 -1;22101 -1;24596 -1;25186 -1;25264 -1;27507 -2;27687 -2;28578 -2;28831 -2;32359 -1;3\
    2455 -1;32889 -1;33005 -1;23617 -1;32540 -1;34793 -1;34830 -1;33103 -2;35041 -2;35288 -2;3\
    5339 -2;35470 -1;35494 -1;35531 -1;35576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07276 B08448.140;22101 B08448.205;24596 B08448.157;25186 B08448.181;25264 B08448.158;27507 B08\
    448.193;27687 B08448.159;28578 B08448.182;28831 B08448.160;27507 B08448.199;27687 B08448.161;2\
    8578 B08448.183;28831 B08448.162;32359 B08448.194;32455 B08448.163;32889 B08448.184;33005 B084\
    48.164;23617 B08448.203;32540 B08448.165;34793 B08448.185;34830 B08448.166;33103 B08448.195;35\
    041 B08448.167;35288 B08448.186;35339 B08448.168;33103 B08448.200;35041 B08448.169;35288 B0844\
    8.187;35339 B08448.170;35470 B08448.196;35494 B08448.171;35531 B08448.188;35576 B08448.172"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07281 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-304861) 16777216, degreeTerms% "07281 1;07285 \
    -1;16831 -1;17494 -1;19924 -2;20308 -2;23586 -1;23864 -1;24591 -2;25261 -2;27685 -4;28827 -4;3\
    2451 -2;33001 -2;32541 -1;34831 -1;35042 -2;35340 -2;35495 -1;35577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07285 B08448.140;16831 B08448.141;17494 B08448.142;19924 B08448.143;20308 B08448.144;19924 B08\
    448.145;20308 B08448.146;23586 B08448.147;23864 B08448.148;24591 B08448.149;25261 B08448.150;2\
    7685 B08448.151;28827 B08448.152;27685 B08448.153;28827 B08448.154;32451 B08448.155;33001 B084\
    48.156;24591 B08448.157;25261 B08448.158;27685 B08448.159;28827 B08448.160;27685 B08448.161;28\
    827 B08448.162;32451 B08448.163;33001 B08448.164;32541 B08448.165;34831 B08448.166;35042 B0844\
    8.167;35340 B08448.168;35042 B08448.169;35340 B08448.170;35495 B08448.171;35577 B08448.172"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07281 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3639105) 67108864, degreeTerms% "07281 1;0\
    7284 -1;17278 -1;17494 -1;20160 -2;20308 -2;23796 -1;23864 -1;25179 -2;25261 -2;28574 -4;2\
    8827 -4;32885 -2;33001 -2;34794 -1;34831 -1;35289 -2;35340 -2;35532 -1;35577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07284 B08448.140;17278 B08448.173;17494 B08448.142;20160 B08448.174;20308 B08448.144;20160 B08\
    448.175;20308 B08448.146;23796 B08448.176;23864 B08448.148;25179 B08448.177;25261 B08448.150;2\
    8574 B08448.178;28827 B08448.152;28574 B08448.179;28827 B08448.154;32885 B08448.180;33001 B084\
    48.156;25179 B08448.181;25261 B08448.158;28574 B08448.182;28827 B08448.160;28574 B08448.183;28\
    827 B08448.162;32885 B08448.184;33001 B08448.164;34794 B08448.185;34831 B08448.166;35289 B0844\
    8.186;35340 B08448.168;35289 B08448.187;35340 B08448.170;35532 B08448.188;35577 B08448.172"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08624
end
end

/- ENReplay.Batches.Degree.B0135 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08640


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07281 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (99303) 33554432, degreeTerms% "07281 1;0728\
    3 -1;18961 -1;19924 -1;20160 -1;20308 -1;23540 -1;23586 -1;23796 -1;23864 -1;27505 -2;2768\
    5 -2;28574 -2;28827 -2;32355 -2;32451 -2;32885 -2;33001 -2;33104 -1;35042 -1;35289 -1;3534\
    0 -1;35471 -1;35495 -1;35532 -1;35577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07283 B08640.0;18961 B08640.1;19924 B08640.2;20160 B08640.3;20308 B08640.4;23540 B08640.5;2358\
    6 B08640.6;23796 B08640.7;23864 B08640.8;27505 B08640.9;27685 B08640.10;28574 B08640.11;28827 \
    B08640.12;32355 B08640.13;32451 B08640.14;32885 B08640.15;33001 B08640.16;27505 B08640.17;2768\
    5 B08640.18;28574 B08640.19;28827 B08640.20;32355 B08640.21;32451 B08640.22;32885 B08640.23;33\
    001 B08640.24;33104 B08640.25;35042 B08640.26;35289 B08640.27;35340 B08640.28;35471 B08640.29;\
    35495 B08640.30;35532 B08640.31;35577 B08640.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (99303) 33554432, degreeTerms% "07281 1;0728\
    3 -1;18961 -1;19924 -1;20160 -1;20308 -1;23540 -1;23586 -1;23796 -1;23864 -1;27505 -2;2768\
    5 -2;28574 -2;28827 -2;32355 -2;32451 -2;32885 -2;33001 -2;33104 -1;35042 -1;35289 -1;3534\
    0 -1;35471 -1;35495 -1;35532 -1;35577 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07281 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-946391) 16777216, degreeTerms% "07281 1;07282 -\
    1;22089 -1;24591 -1;25179 -1;25261 -1;27505 -2;27685 -2;28574 -2;28827 -2;32355 -1;32451 -1;32\
    885 -1;33001 -1;23619 -1;32541 -1;34794 -1;34831 -1;33104 -2;35042 -2;35289 -2;35340 -2;35471 \
    -1;35495 -1;35532 -1;35577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07282 B08640.33;22089 B08640.34;24591 B08640.35;25179 B08640.36;25261 B08640.37;27505 B08\
      640.9;27685 B08640.10;28574 B08640.11;28827 B08640.12;27505 B08640.38;27685 B08640.39;28\
      574 B08640.40;28827 B08640.41;32355 B08640.13;32451 B08640.14;32885 B08640.15;33001 B086\
      40.16;23619 B08640.42;32541 B08640.43;34794 B08640.44;34831 B08640.45;33104 B08640.25;35\
      042 B08640.26;35289 B08640.27;35340 B08640.28;33104 B08640.46;35042 B08640.47;35289 B086\
      40.48;35340 B08640.49;35471 B08640.29;35495 B08640.30;35532 B08640.31;35577 B08640.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-946391) 16777216, degreeTerms% "07281 1;07282 -\
    1;22089 -1;24591 -1;25179 -1;25261 -1;27505 -2;27685 -2;28574 -2;28827 -2;32355 -1;32451 -1;32\
    885 -1;33001 -1;23619 -1;32541 -1;34794 -1;34831 -1;33104 -2;35042 -2;35289 -2;35340 -2;35471 \
    -1;35495 -1;35532 -1;35577 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07286 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-51649) 4194304, degreeTerms% "07286 1;0729\
    1 -1;16832 -1;17495 -1;19922 -2;20310 -2;23587 -1;23866 -1;24592 -1;25262 -1;27681 -2;2882\
    9 -2;32454 -1;33004 -1;24597 -1;25265 -1;27682 -2;28833 -2;32458 -1;33008 -1;32544 -1;3483\
    2 -1;35043 -2;35341 -2;35496 -1;35578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07291 B08640.50;16832 B08640.51;17495 B08640.52;19922 B08640.2;20310 B08640.4;19922 B08640.53;\
    20310 B08640.54;23587 B08640.6;23866 B08640.8;24592 B08640.35;25262 B08640.37;27681 B08640.10;\
    28829 B08640.12;27681 B08640.39;28829 B08640.41;32454 B08640.14;33004 B08640.16;24597 B08640.5\
    5;25265 B08640.56;27682 B08640.18;28833 B08640.20;27682 B08640.57;28833 B08640.58;32458 B08640\
    .22;33008 B08640.24;32544 B08640.43;34832 B08640.45;35043 B08640.26;35341 B08640.28;35043 B086\
    40.47;35341 B08640.49;35496 B08640.30;35578 B08640.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07286 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-653451) 33554432, degreeTerms% "07286 1;07290 -\
    1;17283 -1;17495 -1;20162 -2;20310 -2;23798 -1;23866 -1;25180 -1;25262 -1;28576 -2;28829 -2;32\
    888 -1;33004 -1;25187 -1;25265 -1;28580 -2;28833 -2;32892 -1;33008 -1;34797 -1;34832 -1;35290 \
    -2;35341 -2;35533 -1;35578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07290 B08640.50;17283 B08640.59;17495 B08640.52;20162 B08640.3;20310 B08640.4;20162 B08640.60;\
    20310 B08640.54;23798 B08640.7;23866 B08640.8;25180 B08640.36;25262 B08640.37;28576 B08640.11;\
    28829 B08640.12;28576 B08640.40;28829 B08640.41;32888 B08640.15;33004 B08640.16;25187 B08640.6\
    1;25265 B08640.56;28580 B08640.19;28833 B08640.20;28580 B08640.62;28833 B08640.58;32892 B08640\
    .23;33008 B08640.24;34797 B08640.44;34832 B08640.45;35290 B08640.27;35341 B08640.28;35290 B086\
    40.48;35341 B08640.49;35533 B08640.31;35578 B08640.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07286 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1331707) 67108864, degreeTerms% "07286 1;07\
    289 -1;18948 -1;19922 -1;20162 -1;20310 -1;23541 -1;23587 -1;23798 -1;23866 -1;27501 -1;27\
    681 -1;28576 -1;28829 -1;32358 -1;32454 -1;32888 -1;33004 -1;27502 -1;27682 -1;28580 -1;28\
    833 -1;32362 -1;32458 -1;32892 -1;33008 -1;33106 -1;35043 -1;35290 -1;35341 -1;35472 -1;35\
    496 -1;35533 -1;35578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07289 B08640.0;18948 B08640.1;19922 B08640.2;20162 B08640.3;20310 B08640.4;23541 B08640.5;2358\
    7 B08640.6;23798 B08640.7;23866 B08640.8;27501 B08640.9;27681 B08640.10;28576 B08640.11;28829 \
    B08640.12;32358 B08640.13;32454 B08640.14;32888 B08640.15;33004 B08640.16;27502 B08640.17;2768\
    2 B08640.18;28580 B08640.19;28833 B08640.20;32362 B08640.21;32458 B08640.22;32892 B08640.23;33\
    008 B08640.24;33106 B08640.25;35043 B08640.26;35290 B08640.27;35341 B08640.28;35472 B08640.29;\
    35496 B08640.30;35533 B08640.31;35578 B08640.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1331707) 67108864, degreeTerms% "07286 1;07\
    289 -1;18948 -1;19922 -1;20162 -1;20310 -1;23541 -1;23587 -1;23798 -1;23866 -1;27501 -1;27\
    681 -1;28576 -1;28829 -1;32358 -1;32454 -1;32888 -1;33004 -1;27502 -1;27682 -1;28580 -1;28\
    833 -1;32362 -1;32458 -1;32892 -1;33008 -1;33106 -1;35043 -1;35290 -1;35341 -1;35472 -1;35\
    496 -1;35533 -1;35578 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07286 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-81699) 8388608, degreeTerms% "07286 1;0728\
    8 -1;22091 -1;24592 -1;25180 -1;25262 -1;27501 -2;27681 -2;28576 -2;28829 -2;32358 -1;3245\
    4 -1;32888 -1;33004 -1;23622 -1;32544 -1;34797 -1;34832 -1;33106 -2;35043 -2;35290 -2;3534\
    1 -2;35472 -1;35496 -1;35533 -1;35578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07288 B08640.50;22091 B08640.34;24592 B08640.35;25180 B08640.36;25262 B08640.37;27501 B08\
      640.9;27681 B08640.10;28576 B08640.11;28829 B08640.12;27501 B08640.38;27681 B08640.39;28\
      576 B08640.40;28829 B08640.41;32358 B08640.13;32454 B08640.14;32888 B08640.15;33004 B086\
      40.16;23622 B08640.42;32544 B08640.43;34797 B08640.44;34832 B08640.45;33106 B08640.25;35\
      043 B08640.26;35290 B08640.27;35341 B08640.28;33106 B08640.46;35043 B08640.47;35290 B086\
      40.48;35341 B08640.49;35472 B08640.29;35496 B08640.30;35533 B08640.31;35578 B08640.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07286 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1586179) 67108864, degreeTerms% "07286 1;07287 \
    -1;22103 -1;24597 -1;25187 -1;25265 -1;27502 -2;27682 -2;28580 -2;28833 -2;32362 -1;32458 -1;3\
    2892 -1;33008 -1;23622 -1;32544 -1;34797 -1;34832 -1;33106 -2;35043 -2;35290 -2;35341 -2;3547\
    2 -1;35496 -1;35533 -1;35578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07287 B08640.50;22103 B08640.63;24597 B08640.55;25187 B08640.61;25265 B08640.56;27502 B08640.1\
    7;27682 B08640.18;28580 B08640.19;28833 B08640.20;27502 B08640.64;27682 B08640.57;28580 B08640\
    .62;28833 B08640.58;32362 B08640.21;32458 B08640.22;32892 B08640.23;33008 B08640.24;23622 B086\
    40.42;32544 B08640.43;34797 B08640.44;34832 B08640.45;33106 B08640.25;35043 B08640.26;35290 B0\
    8640.27;35341 B08640.28;33106 B08640.46;35043 B08640.47;35290 B08640.48;35341 B08640.49;35472 \
    B08640.29;35496 B08640.30;35533 B08640.31;35578 B08640.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07292 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-314259) 67108864, degreeTerms% "07292 1;07296 \
    -1;16833 -1;17496 -1;19920 -2;20313 -2;23588 -1;23870 -1;24598 -2;25267 -2;27680 -4;28838 -4;3\
    2465 -2;33015 -2;32551 -1;34833 -1;35044 -2;35342 -2;35497 -1;35579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07296 B08640.50;16833 B08640.51;17496 B08640.52;19920 B08640.2;20313 B08640.4;19920 B08640.53;\
    20313 B08640.54;23588 B08640.6;23870 B08640.8;24598 B08640.35;25267 B08640.37;27680 B08640.10;\
    28838 B08640.12;27680 B08640.39;28838 B08640.41;32465 B08640.14;33015 B08640.16;24598 B08640.5\
    5;25267 B08640.56;27680 B08640.18;28838 B08640.20;27680 B08640.57;28838 B08640.58;32465 B08640\
    .22;33015 B08640.24;32551 B08640.43;34833 B08640.45;35044 B08640.26;35342 B08640.28;35044 B086\
    40.47;35342 B08640.49;35497 B08640.30;35579 B08640.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07292 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2517) 8388608, degreeTerms% "07292 1;07295 -1;\
    17295 -1;17496 -1;20165 -2;20313 -2;23802 -1;23870 -1;25189 -2;25267 -2;28585 -4;28838 -4;3289\
    9 -2;33015 -2;34798 -1;34833 -1;35291 -2;35342 -2;35534 -1;35579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07295 B08640.50;17295 B08640.59;17496 B08640.52;20165 B08640.3;20313 B08640.4;20165 B08640.60;\
    20313 B08640.54;23802 B08640.7;23870 B08640.8;25189 B08640.36;25267 B08640.37;28585 B08640.11;\
    28838 B08640.12;28585 B08640.40;28838 B08640.41;32899 B08640.15;33015 B08640.16;25189 B08640.6\
    1;25267 B08640.56;28585 B08640.19;28838 B08640.20;28585 B08640.62;28838 B08640.58;32899 B08640\
    .23;33015 B08640.24;34798 B08640.44;34833 B08640.45;35291 B08640.27;35342 B08640.28;35291 B086\
    40.48;35342 B08640.49;35534 B08640.31;35579 B08640.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07292 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (111357) 33554432, degreeTerms% "07292 1;07294 -\
    1;18944 -1;19920 -1;20165 -1;20313 -1;23543 -1;23588 -1;23802 -1;23870 -1;27500 -2;27680 -2;28\
    585 -2;28838 -2;32369 -2;32465 -2;32899 -2;33015 -2;33113 -1;35044 -1;35291 -1;35342 -1;35473 \
    -1;35497 -1;35534 -1;35579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07294 B08640.0;18944 B08640.1;19920 B08640.2;20165 B08640.3;20313 B08640.4;23543 B08640.5;2358\
    8 B08640.6;23802 B08640.7;23870 B08640.8;27500 B08640.9;27680 B08640.10;28585 B08640.11;28838 \
    B08640.12;32369 B08640.13;32465 B08640.14;32899 B08640.15;33015 B08640.16;27500 B08640.17;2768\
    0 B08640.18;28585 B08640.19;28838 B08640.20;32369 B08640.21;32465 B08640.22;32899 B08640.23;33\
    015 B08640.24;33113 B08640.25;35044 B08640.26;35291 B08640.27;35342 B08640.28;35473 B08640.29;\
    35497 B08640.30;35534 B08640.31;35579 B08640.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (111357) 33554432, degreeTerms% "07292 1;07294 -\
    1;18944 -1;19920 -1;20165 -1;20313 -1;23543 -1;23588 -1;23802 -1;23870 -1;27500 -2;27680 -2;28\
    585 -2;28838 -2;32369 -2;32465 -2;32899 -2;33015 -2;33113 -1;35044 -1;35291 -1;35342 -1;35473 \
    -1;35497 -1;35534 -1;35579 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07292 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-31407) 2097152, degreeTerms% "07292 1;0729\
    3 -1;22107 -1;24598 -1;25189 -1;25267 -1;27500 -2;27680 -2;28585 -2;28838 -2;32369 -1;3246\
    5 -1;32899 -1;33015 -1;23626 -1;32551 -1;34798 -1;34833 -1;33113 -2;35044 -2;35291 -2;3534\
    2 -2;35473 -1;35497 -1;35534 -1;35579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07293 B08640.33;22107 B08640.34;24598 B08640.35;25189 B08640.36;25267 B08640.37;27500 B08\
      640.9;27680 B08640.10;28585 B08640.11;28838 B08640.12;27500 B08640.38;27680 B08640.39;28\
      585 B08640.40;28838 B08640.41;32369 B08640.13;32465 B08640.14;32899 B08640.15;33015 B086\
      40.16;23626 B08640.42;32551 B08640.43;34798 B08640.44;34833 B08640.45;33113 B08640.25;35\
      044 B08640.26;35291 B08640.27;35342 B08640.28;33113 B08640.46;35044 B08640.47;35291 B086\
      40.48;35342 B08640.49;35473 B08640.29;35497 B08640.30;35534 B08640.31;35579 B08640.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-31407) 2097152, degreeTerms% "07292 1;0729\
    3 -1;22107 -1;24598 -1;25189 -1;25267 -1;27500 -2;27680 -2;28585 -2;28838 -2;32369 -1;3246\
    5 -1;32899 -1;33015 -1;23626 -1;32551 -1;34798 -1;34833 -1;33113 -2;35044 -2;35291 -2;3534\
    2 -2;35473 -1;35497 -1;35534 -1;35579 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08656


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07297 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1307307) 67108864, degreeTerms% "07297 1;07301 \
    -1;16834 -1;17497 -1;19925 -2;20314 -2;23590 -1;23871 -1;24599 -2;25270 -2;27690 -4;28841 -4;3\
    2466 -2;33016 -2;34700 -1;34834 -1;35096 -2;35404 -2;35543 -1;35613 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07301 B08640.65;16834 B08640.66;17497 B08640.67;19925 B08640.68;20314 B08640.69;19925 B08640.7\
    0;20314 B08640.71;23590 B08640.72;23871 B08640.73;24599 B08640.74;25270 B08640.75;27690 B08640\
    .76;28841 B08640.77;27690 B08640.78;28841 B08640.79;32466 B08640.80;33016 B08640.81;24599 B086\
    40.82;25270 B08640.83;27690 B08640.84;28841 B08640.85;27690 B08640.86;28841 B08640.87;32466 B0\
    8640.88;33016 B08640.89;34700 B08640.90;34834 B08640.91;35096 B08640.92;35404 B08640.93;35096 \
    B08640.94;35404 B08640.95;35543 B08640.96;35613 B08640.97"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07297 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (5911) 33554432, degreeTerms% "07297 1;07300 -1;1\
    7296 -1;17497 -1;20166 -2;20314 -2;23803 -1;23871 -1;25192 -2;25270 -2;28588 -4;28841 -4;3290\
    0 -2;33016 -2;34799 -1;34834 -1;35343 -2;35404 -2;35580 -1;35613 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07300 B08640.65;17296 B08640.98;17497 B08640.67;20166 B08640.99;20314 B08640.69;20166 B08\
      640.100;20314 B08640.71;23803 B08640.101;23871 B08640.73;25192 B08640.102;25270 B08640.7\
      5;28588 B08640.103;28841 B08640.77;28588 B08640.104;28841 B08640.79;32900 B08640.105;330\
      16 B08640.81;25192 B08640.106;25270 B08640.83;28588 B08640.107;28841 B08640.85;28588 B08\
      640.108;28841 B08640.87;32900 B08640.109;33016 B08640.89;34799 B08640.110;34834 B08640.9\
      1;35343 B08640.111;35404 B08640.93;35343 B08640.112;35404 B08640.95;35580 B08640.113;356\
      13 B08640.97"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07297 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-544297) 67108864, degreeTerms% "07297 1;07299 -\
    1;19422 -1;19925 -1;20166 -1;20314 -1;23547 -1;23590 -1;23803 -1;23871 -1;27565 -2;27690 -2;28\
    588 -2;28841 -2;32370 -2;32466 -2;32900 -2;33016 -2;35045 -1;35096 -1;35343 -1;35404 -1;35498 \
    -1;35543 -1;35580 -1;35613 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07299 B08640.114;19422 B08640.115;19925 B08640.68;20166 B08640.99;20314 B08640.69;23547 B08640\
    .116;23590 B08640.72;23803 B08640.101;23871 B08640.73;27565 B08640.117;27690 B08640.76;28588 B\
    08640.103;28841 B08640.77;32370 B08640.118;32466 B08640.80;32900 B08640.105;33016 B08640.81;27\
    565 B08640.119;27690 B08640.84;28588 B08640.107;28841 B08640.85;32370 B08640.120;32466 B08640.\
    88;32900 B08640.109;33016 B08640.89;35045 B08640.121;35096 B08640.92;35343 B08640.111;35404 B0\
    8640.93;35498 B08640.122;35543 B08640.96;35580 B08640.113;35613 B08640.97"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-544297) 67108864, degreeTerms% "07297 1;07299 -\
    1;19422 -1;19925 -1;20166 -1;20314 -1;23547 -1;23590 -1;23803 -1;23871 -1;27565 -2;27690 -2;28\
    588 -2;28841 -2;32370 -2;32466 -2;32900 -2;33016 -2;35045 -1;35096 -1;35343 -1;35404 -1;35498 \
    -1;35543 -1;35580 -1;35613 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07297 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-959437) 67108864, degreeTerms% "07297 1;07298 -\
    1;24196 -1;24599 -1;25192 -1;25270 -1;27565 -2;27690 -2;28588 -2;28841 -2;32370 -1;32466 -1;32\
    900 -1;33016 -1;32549 -1;34700 -1;34799 -1;34834 -1;35045 -2;35096 -2;35343 -2;35404 -2;35498 \
    -1;35543 -1;35580 -1;35613 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07298 B08640.123;24196 B08640.124;24599 B08640.74;25192 B08640.102;25270 B08640.75;27565 B0864\
    0.117;27690 B08640.76;28588 B08640.103;28841 B08640.77;27565 B08640.125;27690 B08640.78;28588 \
    B08640.104;28841 B08640.79;32370 B08640.118;32466 B08640.80;32900 B08640.105;33016 B08640.81;3\
    2549 B08640.126;34700 B08640.90;34799 B08640.110;34834 B08640.91;35045 B08640.121;35096 B08640\
    .92;35343 B08640.111;35404 B08640.93;35045 B08640.127;35096 B08640.94;35343 B08640.112;35404 B\
    08640.95;35498 B08640.122;35543 B08640.96;35580 B08640.113;35613 B08640.97"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-959437) 67108864, degreeTerms% "07297 1;07298 -\
    1;24196 -1;24599 -1;25192 -1;25270 -1;27565 -2;27690 -2;28588 -2;28841 -2;32370 -1;32466 -1;32\
    900 -1;33016 -1;32549 -1;34700 -1;34799 -1;34834 -1;35045 -2;35096 -2;35343 -2;35404 -2;35498 \
    -1;35543 -1;35580 -1;35613 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07302 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-178627) 16777216, degreeTerms% "07302 1;07307 -\
    1;16835 -1;17498 -1;19926 -1;20315 -1;19927 -1;20317 -1;23591 -1;23873 -1;24601 -2;25271 -2;27\
    691 -2;28842 -2;27694 -2;28845 -2;32468 -2;33018 -2;34702 -1;34836 -1;35097 -1;35405 -1;35098 \
    -1;35406 -1;35544 -1;35614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07307 B08640.65;16835 B08640.66;17498 B08640.67;19926 B08640.68;20315 B08640.69;19927 B08640.7\
    0;20317 B08640.71;23591 B08640.72;23873 B08640.73;24601 B08640.74;25271 B08640.75;27691 B08640\
    .76;28842 B08640.77;27694 B08640.78;28845 B08640.79;32468 B08640.80;33018 B08640.81;24601 B086\
    40.82;25271 B08640.83;27691 B08640.84;28842 B08640.85;27694 B08640.86;28845 B08640.87;32468 B0\
    8640.88;33018 B08640.89;34702 B08640.90;34836 B08640.91;35097 B08640.92;35405 B08640.93;35098 \
    B08640.94;35406 B08640.95;35544 B08640.96;35614 B08640.97"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07302 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (69033) 67108864, degreeTerms% "07302 1;0730\
    6 -1;17299 -1;17498 -1;20167 -1;20315 -1;20168 -1;20317 -1;23804 -1;23873 -1;25193 -2;2527\
    1 -2;28589 -2;28842 -2;28591 -2;28845 -2;32901 -2;33018 -2;34800 -1;34836 -1;35344 -1;3540\
    5 -1;35345 -1;35406 -1;35581 -1;35614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07306 B08640.65;17299 B08640.98;17498 B08640.67;20167 B08640.99;20315 B08640.69;20168 B08\
      640.100;20317 B08640.71;23804 B08640.101;23873 B08640.73;25193 B08640.102;25271 B08640.7\
      5;28589 B08640.103;28842 B08640.77;28591 B08640.104;28845 B08640.79;32901 B08640.105;330\
      18 B08640.81;25193 B08640.106;25271 B08640.83;28589 B08640.107;28842 B08640.85;28591 B08\
      640.108;28845 B08640.87;32901 B08640.109;33018 B08640.89;34800 B08640.110;34836 B08640.9\
      1;35344 B08640.111;35405 B08640.93;35345 B08640.112;35406 B08640.95;35581 B08640.113;356\
      14 B08640.97"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07302 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-526077) 33554432, degreeTerms% "07302 1;07305 -\
    1;19407 -1;19926 -1;20167 -1;20315 -1;23548 -1;23591 -1;23804 -1;23873 -1;27556 -2;27691 -2;28\
    589 -2;28842 -2;32371 -2;32468 -2;32901 -2;33018 -2;35046 -1;35097 -1;35344 -1;35405 -1;35499 \
    -1;35544 -1;35581 -1;35614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07305 B08640.65;19407 B08640.115;19926 B08640.68;20167 B08640.99;20315 B08640.69;23548 B08640.\
    116;23591 B08640.72;23804 B08640.101;23873 B08640.73;27556 B08640.117;27691 B08640.76;28589 B0\
    8640.103;28842 B08640.77;32371 B08640.118;32468 B08640.80;32901 B08640.105;33018 B08640.81;275\
    56 B08640.119;27691 B08640.84;28589 B08640.107;28842 B08640.85;32371 B08640.120;32468 B08640.8\
    8;32901 B08640.109;33018 B08640.89;35046 B08640.121;35097 B08640.92;35344 B08640.111;35405 B08\
    640.93;35499 B08640.122;35544 B08640.96;35581 B08640.113;35614 B08640.97"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07302 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-194995) 16777216, degreeTerms% "07302 1;07304 -\
    1;19424 -1;19927 -1;20168 -1;20317 -1;23548 -1;23591 -1;23804 -1;23873 -1;27568 -2;27694 -2;28\
    591 -2;28845 -2;32371 -2;32468 -2;32901 -2;33018 -2;35047 -1;35098 -1;35345 -1;35406 -1;35499 \
    -1;35544 -1;35581 -1;35614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07304 B08640.65;19424 B08640.128;19927 B08640.70;20168 B08640.100;20317 B08640.71;23548 B08640\
    .116;23591 B08640.72;23804 B08640.101;23873 B08640.73;27568 B08640.125;27694 B08640.78;28591 B\
    08640.104;28845 B08640.79;32371 B08640.118;32468 B08640.80;32901 B08640.105;33018 B08640.81;27\
    568 B08640.129;27694 B08640.86;28591 B08640.108;28845 B08640.87;32371 B08640.120;32468 B08640.\
    88;32901 B08640.109;33018 B08640.89;35047 B08640.127;35098 B08640.94;35345 B08640.112;35406 B0\
    8640.95;35499 B08640.122;35544 B08640.96;35581 B08640.113;35614 B08640.97"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07302 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-191469) 16777216, degreeTerms% "07302 1;07\
    303 -1;24197 -1;24601 -1;25193 -1;25271 -1;27556 -1;27691 -1;28589 -1;28842 -1;27568 -1;27\
    694 -1;28591 -1;28845 -1;32371 -1;32468 -1;32901 -1;33018 -1;32547 -1;34702 -1;34800 -1;34\
    836 -1;35046 -1;35097 -1;35344 -1;35405 -1;35047 -1;35098 -1;35345 -1;35406 -1;35499 -1;35\
    544 -1;35581 -1;35614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07303 B08640.123;24197 B08640.124;24601 B08640.74;25193 B08640.102;25271 B08640.75;27556 B0864\
    0.117;27691 B08640.76;28589 B08640.103;28842 B08640.77;27568 B08640.125;27694 B08640.78;28591 \
    B08640.104;28845 B08640.79;32371 B08640.118;32468 B08640.80;32901 B08640.105;33018 B08640.81;3\
    2547 B08640.126;34702 B08640.90;34800 B08640.110;34836 B08640.91;35046 B08640.121;35097 B08640\
    .92;35344 B08640.111;35405 B08640.93;35047 B08640.127;35098 B08640.94;35345 B08640.112;35406 B\
    08640.95;35499 B08640.122;35544 B08640.96;35581 B08640.113;35614 B08640.97"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-191469) 16777216, degreeTerms% "07302 1;07\
    303 -1;24197 -1;24601 -1;25193 -1;25271 -1;27556 -1;27691 -1;28589 -1;28842 -1;27568 -1;27\
    694 -1;28591 -1;28845 -1;32371 -1;32468 -1;32901 -1;33018 -1;32547 -1;34702 -1;34800 -1;34\
    836 -1;35046 -1;35097 -1;35344 -1;35405 -1;35047 -1;35098 -1;35345 -1;35406 -1;35499 -1;35\
    544 -1;35581 -1;35614 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07308 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-764719) 33554432, degreeTerms% "07308 1;07313 \
    -1;16836 -1;17499 -1;19928 -2;20318 -2;23592 -1;23874 -1;24600 -1;25272 -1;27693 -2;28844 -2;3\
    2469 -1;33019 -1;24603 -1;25273 -1;27695 -2;28846 -2;32470 -1;33020 -1;34703 -1;34837 -1;3509\
    9 -2;35407 -2;35545 -1;35615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07313 B08640.65;16836 B08640.66;17499 B08640.67;19928 B08640.68;20318 B08640.69;19928 B08640.7\
    0;20318 B08640.71;23592 B08640.72;23874 B08640.73;24600 B08640.74;25272 B08640.75;27693 B08640\
    .76;28844 B08640.77;27693 B08640.78;28844 B08640.79;32469 B08640.80;33019 B08640.81;24603 B086\
    40.82;25273 B08640.83;27695 B08640.84;28846 B08640.85;27695 B08640.86;28846 B08640.87;32470 B0\
    8640.88;33020 B08640.89;34703 B08640.130;34837 B08640.91;35099 B08640.92;35407 B08640.93;3509\
    9 B08640.94;35407 B08640.95;35545 B08640.96;35615 B08640.97"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07308 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-770419) 67108864, degreeTerms% "07308 1;07312 \
    -1;17300 -1;17499 -1;20169 -2;20318 -2;23805 -1;23874 -1;25194 -1;25272 -1;28590 -2;28844 -2;3\
    2902 -1;33019 -1;25195 -1;25273 -1;28592 -2;28846 -2;32903 -1;33020 -1;34801 -1;34837 -1;3534\
    6 -2;35407 -2;35582 -1;35615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07312 B08640.65;17300 B08640.98;17499 B08640.67;20169 B08640.99;20318 B08640.69;20169 B08\
      640.100;20318 B08640.71;23805 B08640.101;23874 B08640.73;25194 B08640.102;25272 B08640.7\
      5;28590 B08640.103;28844 B08640.77;28590 B08640.104;28844 B08640.79;32902 B08640.105;330\
      19 B08640.81;25195 B08640.106;25273 B08640.83;28592 B08640.107;28846 B08640.85;28592 B08\
      640.108;28846 B08640.87;32903 B08640.109;33020 B08640.89;34801 B08640.110;34837 B08640.9\
      1;35346 B08640.111;35407 B08640.93;35346 B08640.112;35407 B08640.95;35582 B08640.113;356\
      15 B08640.97"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07308 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-939163) 67108864, degreeTerms% "07308 1;07\
    311 -1;19423 -1;19928 -1;20169 -1;20318 -1;23549 -1;23592 -1;23805 -1;23874 -1;27566 -1;27\
    693 -1;28590 -1;28844 -1;32372 -1;32469 -1;32902 -1;33019 -1;27567 -1;27695 -1;28592 -1;28\
    846 -1;32373 -1;32470 -1;32903 -1;33020 -1;35048 -1;35099 -1;35346 -1;35407 -1;35500 -1;35\
    545 -1;35582 -1;35615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07311 B08640.114;19423 B08640.115;19928 B08640.68;20169 B08640.99;20318 B08640.69;23549 B08640\
    .116;23592 B08640.72;23805 B08640.101;23874 B08640.73;27566 B08640.117;27693 B08640.76;28590 B\
    08640.103;28844 B08640.77;32372 B08640.118;32469 B08640.80;32902 B08640.105;33019 B08640.81;27\
    567 B08640.119;27695 B08640.84;28592 B08640.107;28846 B08640.85;32373 B08640.120;32470 B08640.\
    88;32903 B08640.109;33020 B08640.89;35048 B08640.121;35099 B08640.92;35346 B08640.111;35407 B0\
    8640.93;35500 B08640.122;35545 B08640.96;35582 B08640.113;35615 B08640.97"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-939163) 67108864, degreeTerms% "07308 1;07\
    311 -1;19423 -1;19928 -1;20169 -1;20318 -1;23549 -1;23592 -1;23805 -1;23874 -1;27566 -1;27\
    693 -1;28590 -1;28844 -1;32372 -1;32469 -1;32902 -1;33019 -1;27567 -1;27695 -1;28592 -1;28\
    846 -1;32373 -1;32470 -1;32903 -1;33020 -1;35048 -1;35099 -1;35346 -1;35407 -1;35500 -1;35\
    545 -1;35582 -1;35615 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08672


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07308 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1456107) 67108864, degreeTerms% "07308 1;07310 \
    -1;24178 -1;24600 -1;25194 -1;25272 -1;27566 -2;27693 -2;28590 -2;28844 -2;32372 -1;32469 -1;3\
    2902 -1;33019 -1;32531 -1;34703 -1;34801 -1;34837 -1;35048 -2;35099 -2;35346 -2;35407 -2;3550\
    0 -1;35545 -1;35582 -1;35615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07310 B08640.65;24178 B08640.124;24600 B08640.74;25194 B08640.102;25272 B08640.75;27566 B08640\
    .117;27693 B08640.76;28590 B08640.103;28844 B08640.77;27566 B08640.125;27693 B08640.78;28590 B\
    08640.104;28844 B08640.79;32372 B08640.118;32469 B08640.80;32902 B08640.105;33019 B08640.81;32\
    531 B08640.126;34703 B08640.130;34801 B08640.110;34837 B08640.91;35048 B08640.121;35099 B08640\
    .92;35346 B08640.111;35407 B08640.93;35048 B08640.127;35099 B08640.94;35346 B08640.112;35407 B\
    08640.95;35500 B08640.122;35545 B08640.96;35582 B08640.113;35615 B08640.97"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07308 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-341449) 67108864, degreeTerms% "07308 1;07309 -\
    1;24198 -1;24603 -1;25195 -1;25273 -1;27567 -2;27695 -2;28592 -2;28846 -2;32373 -1;32470 -1;32\
    903 -1;33020 -1;32531 -1;34703 -1;34801 -1;34837 -1;35048 -2;35099 -2;35346 -2;35407 -2;35500 \
    -1;35545 -1;35582 -1;35615 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07309 B08640.65;24198 B08640.131;24603 B08640.82;25195 B08640.106;25273 B08640.83;27567 B08640\
    .119;27695 B08640.84;28592 B08640.107;28846 B08640.85;27567 B08640.129;27695 B08640.86;28592 B\
    08640.108;28846 B08640.87;32373 B08640.120;32470 B08640.88;32903 B08640.109;33020 B08640.89;32\
    531 B08640.126;34703 B08640.130;34801 B08640.110;34837 B08640.91;35048 B08640.121;35099 B08640\
    .92;35346 B08640.111;35407 B08640.93;35048 B08640.127;35099 B08640.94;35346 B08640.112;35407 B\
    08640.95;35500 B08640.122;35545 B08640.96;35582 B08640.113;35615 B08640.97"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07314 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-524181) 33554432, degreeTerms% "07314 1;07319 -\
    1;16838 -1;17500 -1;19929 -2;20320 -2;23593 -1;23876 -1;24604 -1;25274 -1;27696 -2;28848 -2;32\
    471 -1;33022 -1;24605 -1;25275 -1;27697 -2;28849 -2;32472 -1;33023 -1;34704 -1;34839 -1;35102 \
    -2;35411 -2;35548 -1;35619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07319 B08640.65;16838 B08640.66;17500 B08640.67;19929 B08640.68;20320 B08640.69;19929 B08640.7\
    0;20320 B08640.71;23593 B08640.72;23876 B08640.73;24604 B08640.74;25274 B08640.75;27696 B08640\
    .76;28848 B08640.77;27696 B08640.78;28848 B08640.79;32471 B08640.80;33022 B08640.81;24605 B086\
    40.82;25275 B08640.83;27697 B08640.84;28849 B08640.85;27697 B08640.86;28849 B08640.87;32472 B0\
    8640.88;33023 B08640.89;34704 B08640.90;34839 B08640.91;35102 B08640.92;35411 B08640.93;35102 \
    B08640.94;35411 B08640.95;35548 B08640.96;35619 B08640.97"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07314 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4795) 2097152, degreeTerms% "07314 1;07318 \
    -1;17297 -1;17500 -1;20171 -2;20320 -2;23807 -1;23876 -1;25196 -1;25274 -1;28594 -2;28848 \
    -2;32905 -1;33022 -1;25198 -1;25275 -1;28595 -2;28849 -2;32906 -1;33023 -1;34803 -1;34839 \
    -1;35350 -2;35411 -2;35586 -1;35619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07318 B08640.65;17297 B08640.98;17500 B08640.67;20171 B08640.99;20320 B08640.69;20171 B08\
      640.100;20320 B08640.71;23807 B08640.101;23876 B08640.73;25196 B08640.102;25274 B08640.7\
      5;28594 B08640.103;28848 B08640.77;28594 B08640.104;28848 B08640.79;32905 B08640.105;330\
      22 B08640.81;25198 B08640.106;25275 B08640.83;28595 B08640.107;28849 B08640.85;28595 B08\
      640.108;28849 B08640.87;32906 B08640.109;33023 B08640.89;34803 B08640.110;34839 B08640.9\
      1;35350 B08640.111;35411 B08640.93;35350 B08640.112;35411 B08640.95;35586 B08640.113;356\
      19 B08640.97"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07314 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-160713) 33554432, degreeTerms% "07314 1;07317 -\
    1;19425 -1;19929 -1;20171 -1;20320 -1;23550 -1;23593 -1;23807 -1;23876 -1;27571 -1;27696 -1;28\
    594 -1;28848 -1;32374 -1;32471 -1;32905 -1;33022 -1;27572 -1;27697 -1;28595 -1;28849 -1;32375 \
    -1;32472 -1;32906 -1;33023 -1;35051 -1;35102 -1;35350 -1;35411 -1;35503 -1;35548 -1;35586 -1;3\
    5619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07317 B08640.114;19425 B08640.115;19929 B08640.68;20171 B08640.99;20320 B08640.69;23550 B08640\
    .116;23593 B08640.72;23807 B08640.101;23876 B08640.73;27571 B08640.117;27696 B08640.76;28594 B\
    08640.103;28848 B08640.77;32374 B08640.118;32471 B08640.80;32905 B08640.105;33022 B08640.81;27\
    572 B08640.119;27697 B08640.84;28595 B08640.107;28849 B08640.85;32375 B08640.120;32472 B08640.\
    88;32906 B08640.109;33023 B08640.89;35051 B08640.121;35102 B08640.92;35350 B08640.111;35411 B0\
    8640.93;35503 B08640.122;35548 B08640.96;35586 B08640.113;35619 B08640.97"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-160713) 33554432, degreeTerms% "07314 1;07317 -\
    1;19425 -1;19929 -1;20171 -1;20320 -1;23550 -1;23593 -1;23807 -1;23876 -1;27571 -1;27696 -1;28\
    594 -1;28848 -1;32374 -1;32471 -1;32905 -1;33022 -1;27572 -1;27697 -1;28595 -1;28849 -1;32375 \
    -1;32472 -1;32906 -1;33023 -1;35051 -1;35102 -1;35350 -1;35411 -1;35503 -1;35548 -1;35586 -1;3\
    5619 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07314 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (556287) 67108864, degreeTerms% "07314 1;0731\
    6 -1;24185 -1;24604 -1;25196 -1;25274 -1;27571 -2;27696 -2;28594 -2;28848 -2;32374 -1;3247\
    1 -1;32905 -1;33022 -1;32538 -1;34704 -1;34803 -1;34839 -1;35051 -2;35102 -2;35350 -2;3541\
    1 -2;35503 -1;35548 -1;35586 -1;35619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07316 B08640.65;24185 B08640.124;24604 B08640.74;25196 B08640.102;25274 B08640.75;27571 B08640\
    .117;27696 B08640.76;28594 B08640.103;28848 B08640.77;27571 B08640.125;27696 B08640.78;28594 B\
    08640.104;28848 B08640.79;32374 B08640.118;32471 B08640.80;32905 B08640.105;33022 B08640.81;32\
    538 B08640.126;34704 B08640.90;34803 B08640.110;34839 B08640.91;35051 B08640.121;35102 B08640.\
    92;35350 B08640.111;35411 B08640.93;35051 B08640.127;35102 B08640.94;35350 B08640.112;35411 B0\
    8640.95;35503 B08640.122;35548 B08640.96;35586 B08640.113;35619 B08640.97"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07314 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-139571) 16777216, degreeTerms% "07314 1;07315 -\
    1;24199 -1;24605 -1;25198 -1;25275 -1;27572 -2;27697 -2;28595 -2;28849 -2;32375 -1;32472 -1;32\
    906 -1;33023 -1;32538 -1;34704 -1;34803 -1;34839 -1;35051 -2;35102 -2;35350 -2;35411 -2;35503 \
    -1;35548 -1;35586 -1;35619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07315 B08640.65;24199 B08640.131;24605 B08640.82;25198 B08640.106;25275 B08640.83;27572 B08640\
    .119;27697 B08640.84;28595 B08640.107;28849 B08640.85;27572 B08640.129;27697 B08640.86;28595 B\
    08640.108;28849 B08640.87;32375 B08640.120;32472 B08640.88;32906 B08640.109;33023 B08640.89;32\
    538 B08640.126;34704 B08640.90;34803 B08640.110;34839 B08640.91;35051 B08640.121;35102 B08640.\
    92;35350 B08640.111;35411 B08640.93;35051 B08640.127;35102 B08640.94;35350 B08640.112;35411 B0\
    8640.95;35503 B08640.122;35548 B08640.96;35586 B08640.113;35619 B08640.97"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07320 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1220755) 67108864, degreeTerms% "07320 1;07324 \
    -1;16839 -1;17501 -1;19930 -2;20322 -2;23594 -1;23878 -1;24607 -2;25276 -2;27699 -4;28851 -4;3\
    2475 -2;33026 -2;34706 -1;34841 -1;35103 -2;35412 -2;35549 -1;35620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07324 B08640.65;16839 B08640.66;17501 B08640.67;19930 B08640.68;20322 B08640.69;19930 B08640.7\
    0;20322 B08640.71;23594 B08640.72;23878 B08640.73;24607 B08640.74;25276 B08640.75;27699 B08640\
    .76;28851 B08640.77;27699 B08640.78;28851 B08640.79;32475 B08640.80;33026 B08640.81;24607 B086\
    40.82;25276 B08640.83;27699 B08640.84;28851 B08640.85;27699 B08640.86;28851 B08640.87;32475 B0\
    8640.88;33026 B08640.89;34706 B08640.90;34841 B08640.91;35103 B08640.92;35412 B08640.93;35103 \
    B08640.94;35412 B08640.95;35549 B08640.96;35620 B08640.97"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07320 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (186103) 67108864, degreeTerms% "07320 1;0732\
    3 -1;17301 -1;17501 -1;20173 -2;20322 -2;23809 -1;23878 -1;25199 -2;25276 -2;28597 -4;2885\
    1 -4;32909 -2;33026 -2;34805 -1;34841 -1;35351 -2;35412 -2;35587 -1;35620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07323 B08640.65;17301 B08640.98;17501 B08640.67;20173 B08640.99;20322 B08640.69;20173 B08\
      640.100;20322 B08640.71;23809 B08640.101;23878 B08640.73;25199 B08640.102;25276 B08640.7\
      5;28597 B08640.103;28851 B08640.77;28597 B08640.104;28851 B08640.79;32909 B08640.105;330\
      26 B08640.81;25199 B08640.106;25276 B08640.83;28597 B08640.107;28851 B08640.85;28597 B08\
      640.108;28851 B08640.87;32909 B08640.109;33026 B08640.89;34805 B08640.110;34841 B08640.9\
      1;35351 B08640.111;35412 B08640.93;35351 B08640.112;35412 B08640.95;35587 B08640.113;356\
      20 B08640.97"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07320 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-185513) 33554432, degreeTerms% "07320 1;07322 \
    -1;19413 -1;19930 -1;20173 -1;20322 -1;23551 -1;23594 -1;23809 -1;23878 -1;27570 -2;27699 -2;2\
    8597 -2;28851 -2;32378 -2;32475 -2;32909 -2;33026 -2;35052 -1;35103 -1;35351 -1;35412 -1;3550\
    4 -1;35549 -1;35587 -1;35620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07322 B08640.114;19413 B08640.115;19930 B08640.68;20173 B08640.99;20322 B08640.69;23551 B08640\
    .116;23594 B08640.72;23809 B08640.101;23878 B08640.73;27570 B08640.117;27699 B08640.76;28597 B\
    08640.103;28851 B08640.77;32378 B08640.118;32475 B08640.80;32909 B08640.105;33026 B08640.81;27\
    570 B08640.119;27699 B08640.84;28597 B08640.107;28851 B08640.85;32378 B08640.120;32475 B08640.\
    88;32909 B08640.109;33026 B08640.89;35052 B08640.121;35103 B08640.92;35351 B08640.111;35412 B0\
    8640.93;35504 B08640.122;35549 B08640.96;35587 B08640.113;35620 B08640.97"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-185513) 33554432, degreeTerms% "07320 1;07322 \
    -1;19413 -1;19930 -1;20173 -1;20322 -1;23551 -1;23594 -1;23809 -1;23878 -1;27570 -2;27699 -2;2\
    8597 -2;28851 -2;32378 -2;32475 -2;32909 -2;33026 -2;35052 -1;35103 -1;35351 -1;35412 -1;3550\
    4 -1;35549 -1;35587 -1;35620 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07320 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-221707) 67108864, degreeTerms% "07320 1;07321 \
    -1;24200 -1;24607 -1;25199 -1;25276 -1;27570 -2;27699 -2;28597 -2;28851 -2;32378 -1;32475 -1;3\
    2909 -1;33026 -1;32550 -1;34706 -1;34805 -1;34841 -1;35052 -2;35103 -2;35351 -2;35412 -2;3550\
    4 -1;35549 -1;35587 -1;35620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07321 B08640.123;24200 B08640.124;24607 B08640.74;25199 B08640.102;25276 B08640.75;27570 B0864\
    0.117;27699 B08640.76;28597 B08640.103;28851 B08640.77;27570 B08640.125;27699 B08640.78;28597 \
    B08640.104;28851 B08640.79;32378 B08640.118;32475 B08640.80;32909 B08640.105;33026 B08640.81;3\
    2550 B08640.126;34706 B08640.90;34805 B08640.110;34841 B08640.91;35052 B08640.121;35103 B08640\
    .92;35351 B08640.111;35412 B08640.93;35052 B08640.127;35103 B08640.94;35351 B08640.112;35412 B\
    08640.95;35504 B08640.122;35549 B08640.96;35587 B08640.113;35620 B08640.97"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-221707) 67108864, degreeTerms% "07320 1;07321 \
    -1;24200 -1;24607 -1;25199 -1;25276 -1;27570 -2;27699 -2;28597 -2;28851 -2;32378 -1;32475 -1;3\
    2909 -1;33026 -1;32550 -1;34706 -1;34805 -1;34841 -1;35052 -2;35103 -2;35351 -2;35412 -2;3550\
    4 -1;35549 -1;35587 -1;35620 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07325 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1335479) 67108864, degreeTerms% "07325 1;0\
    7330 -1;16840 -1;17502 -1;19925 -1;20323 -1;19931 -1;20338 -1;23595 -1;23886 -1;24608 -2;2\
    5278 -2;27690 -2;28853 -2;27710 -2;28883 -2;32485 -2;33037 -2;34707 -1;34842 -1;35104 -1;3\
    5413 -1;35111 -1;35421 -1;35550 -1;35621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07330 B08640.65;16840 B08640.66;17502 B08640.67;19925 B08640.132;20323 B08640.69;19931 B08640.\
    70;20338 B08640.71;23595 B08640.72;23886 B08640.73;24608 B08640.74;25278 B08640.75;27690 B0864\
    0.133;28853 B08640.77;27710 B08640.78;28883 B08640.79;32485 B08640.80;33037 B08640.81;24608 B0\
    8640.82;25278 B08640.83;27690 B08640.134;28853 B08640.85;27710 B08640.86;28883 B08640.87;3248\
    5 B08640.88;33037 B08640.89;34707 B08640.130;34842 B08640.91;35104 B08640.92;35413 B08640.93;3\
    5111 B08640.94;35421 B08640.95;35550 B08640.96;35621 B08640.97"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07325 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-402641) 16777216, degreeTerms% "07325 1;07329 \
    -1;17313 -1;17502 -1;20174 -1;20323 -1;20181 -1;20338 -1;23810 -1;23886 -1;25201 -2;25278 -2;2\
    8599 -2;28853 -2;28618 -2;28883 -2;32910 -2;33037 -2;34806 -1;34842 -1;35352 -1;35413 -1;3536\
    0 -1;35421 -1;35588 -1;35621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07329 B08640.65;17313 B08640.98;17502 B08640.67;20174 B08640.99;20323 B08640.69;20181 B08\
      640.100;20338 B08640.71;23810 B08640.101;23886 B08640.73;25201 B08640.102;25278 B08640.7\
      5;28599 B08640.103;28853 B08640.77;28618 B08640.104;28883 B08640.79;32910 B08640.105;330\
      37 B08640.81;25201 B08640.106;25278 B08640.83;28599 B08640.107;28853 B08640.85;28618 B08\
      640.108;28883 B08640.87;32910 B08640.109;33037 B08640.89;34806 B08640.110;34842 B08640.9\
      1;35352 B08640.111;35413 B08640.93;35360 B08640.112;35421 B08640.95;35588 B08640.113;356\
      21 B08640.97"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08688


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07325 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1567141) 67108864, degreeTerms% "07325 1;07328 \
    -1;19404 -1;19925 -1;20174 -1;20323 -1;23553 -1;23595 -1;23810 -1;23886 -1;27555 -2;27690 -2;2\
    8599 -2;28853 -2;32379 -2;32485 -2;32910 -2;33037 -2;35053 -1;35104 -1;35352 -1;35413 -1;3550\
    5 -1;35550 -1;35588 -1;35621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07328 B08640.65;19404 B08640.115;19925 B08640.132;20174 B08640.99;20323 B08640.69;23553 B08640\
    .116;23595 B08640.72;23810 B08640.101;23886 B08640.73;27555 B08640.117;27690 B08640.133;28599 \
    B08640.103;28853 B08640.77;32379 B08640.118;32485 B08640.80;32910 B08640.105;33037 B08640.81;2\
    7555 B08640.119;27690 B08640.134;28599 B08640.107;28853 B08640.85;32379 B08640.120;32485 B0864\
    0.88;32910 B08640.109;33037 B08640.89;35053 B08640.121;35104 B08640.92;35352 B08640.111;35413 \
    B08640.93;35505 B08640.122;35550 B08640.96;35588 B08640.113;35621 B08640.97"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07325 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-486477) 67108864, degreeTerms% "07325 1;07327 -\
    1;19431 -1;19931 -1;20181 -1;20338 -1;23553 -1;23595 -1;23810 -1;23886 -1;27589 -2;27710 -2;28\
    618 -2;28883 -2;32379 -2;32485 -2;32910 -2;33037 -2;35060 -1;35111 -1;35360 -1;35421 -1;35505 \
    -1;35550 -1;35588 -1;35621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07327 B08640.65;19431 B08640.128;19931 B08640.70;20181 B08640.100;20338 B08640.71;23553 B08640\
    .116;23595 B08640.72;23810 B08640.101;23886 B08640.73;27589 B08640.125;27710 B08640.78;28618 B\
    08640.104;28883 B08640.79;32379 B08640.118;32485 B08640.80;32910 B08640.105;33037 B08640.81;27\
    589 B08640.129;27710 B08640.86;28618 B08640.108;28883 B08640.87;32379 B08640.120;32485 B08640.\
    88;32910 B08640.109;33037 B08640.89;35060 B08640.127;35111 B08640.94;35360 B08640.112;35421 B0\
    8640.95;35505 B08640.122;35550 B08640.96;35588 B08640.113;35621 B08640.97"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07325 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-719929) 67108864, degreeTerms% "07325 1;07326 -\
    1;24201 -1;24608 -1;25201 -1;25278 -1;27555 -1;27690 -1;28599 -1;28853 -1;27589 -1;27710 -1;28\
    618 -1;28883 -1;32379 -1;32485 -1;32910 -1;33037 -1;32545 -1;34707 -1;34806 -1;34842 -1;35053 \
    -1;35104 -1;35352 -1;35413 -1;35060 -1;35111 -1;35360 -1;35421 -1;35505 -1;35550 -1;35588 -1;3\
    5621 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07326 B08640.123;24201 B08640.124;24608 B08640.74;25201 B08640.102;25278 B08640.75;27555 \
      B08640.117;27690 B08640.133;28599 B08640.103;28853 B08640.77;27589 B08640.125;27710 B086\
      40.78;28618 B08640.104;28883 B08640.79;32379 B08640.118;32485 B08640.80;32910 B08640.105\
      \x3b33037 B08640.81;32545 B08640.126;34707 B08640.130;34806 B08640.110;34842 B08640.91;3\
      5053 B08640.121;35104 B08640.92;35352 B08640.111;35413 B08640.93;35060 B08640.127;35111 \
      B08640.94;35360 B08640.112;35421 B08640.95;35505 B08640.122;35550 B08640.96;35588 B08640\
      .113;35621 B08640.97"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-719929) 67108864, degreeTerms% "07325 1;07326 -\
    1;24201 -1;24608 -1;25201 -1;25278 -1;27555 -1;27690 -1;28599 -1;28853 -1;27589 -1;27710 -1;28\
    618 -1;28883 -1;32379 -1;32485 -1;32910 -1;33037 -1;32545 -1;34707 -1;34806 -1;34842 -1;35053 \
    -1;35104 -1;35352 -1;35413 -1;35060 -1;35111 -1;35360 -1;35421 -1;35505 -1;35550 -1;35588 -1;3\
    5621 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07331 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-914769) 67108864, degreeTerms% "07331 1;07335 -\
    1;16841 -1;17503 -1;19928 -2;20325 -2;23596 -1;23887 -1;24609 -2;25280 -2;27695 -4;28856 -4;32\
    486 -2;33038 -2;34708 -1;34843 -1;35105 -2;35414 -2;35551 -1;35622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07335 B08640.65;16841 B08640.66;17503 B08640.67;19928 B08640.132;20325 B08640.69;19928 B0\
      8640.135;20325 B08640.71;23596 B08640.72;23887 B08640.73;24609 B08640.74;25280 B08640.75\
      \x3b27695 B08640.133;28856 B08640.77;27695 B08640.136;28856 B08640.79;32486 B08640.80;33\
      038 B08640.81;24609 B08640.82;25280 B08640.83;27695 B08640.134;28856 B08640.85;27695 B08\
      640.137;28856 B08640.87;32486 B08640.88;33038 B08640.89;34708 B08640.130;34843 B08640.91\
      \x3b35105 B08640.92;35414 B08640.93;35105 B08640.94;35414 B08640.95;35551 B08640.96;3562\
      2 B08640.97"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07331 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1431591) 67108864, degreeTerms% "07331 1;07334 \
    -1;17314 -1;17503 -1;20175 -2;20325 -2;23811 -1;23887 -1;25203 -2;25280 -2;28601 -4;28856 -4;3\
    2911 -2;33038 -2;34807 -1;34843 -1;35353 -2;35414 -2;35589 -1;35622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07334 B08640.65;17314 B08640.98;17503 B08640.67;20175 B08640.99;20325 B08640.69;20175 B08\
      640.100;20325 B08640.71;23811 B08640.101;23887 B08640.73;25203 B08640.102;25280 B08640.7\
      5;28601 B08640.103;28856 B08640.77;28601 B08640.104;28856 B08640.79;32911 B08640.105;330\
      38 B08640.81;25203 B08640.106;25280 B08640.83;28601 B08640.107;28856 B08640.85;28601 B08\
      640.108;28856 B08640.87;32911 B08640.109;33038 B08640.89;34807 B08640.110;34843 B08640.9\
      1;35353 B08640.111;35414 B08640.93;35353 B08640.112;35414 B08640.95;35589 B08640.113;356\
      22 B08640.97"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07331 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-623851) 33554432, degreeTerms% "07331 1;07333 -\
    1;19409 -1;19928 -1;20175 -1;20325 -1;23554 -1;23596 -1;23811 -1;23887 -1;27559 -2;27695 -2;28\
    601 -2;28856 -2;32380 -2;32486 -2;32911 -2;33038 -2;35054 -1;35105 -1;35353 -1;35414 -1;35506 \
    -1;35551 -1;35589 -1;35622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07333 B08640.114;19409 B08640.115;19928 B08640.132;20175 B08640.99;20325 B08640.69;23554 \
      B08640.116;23596 B08640.72;23811 B08640.101;23887 B08640.73;27559 B08640.117;27695 B0864\
      0.133;28601 B08640.103;28856 B08640.77;32380 B08640.118;32486 B08640.80;32911 B08640.105\
      \x3b33038 B08640.81;27559 B08640.119;27695 B08640.134;28601 B08640.107;28856 B08640.85;3\
      2380 B08640.120;32486 B08640.88;32911 B08640.109;33038 B08640.89;35054 B08640.121;35105 \
      B08640.92;35353 B08640.111;35414 B08640.93;35506 B08640.122;35551 B08640.96;35589 B08640\
      .113;35622 B08640.97"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-623851) 33554432, degreeTerms% "07331 1;07333 -\
    1;19409 -1;19928 -1;20175 -1;20325 -1;23554 -1;23596 -1;23811 -1;23887 -1;27559 -2;27695 -2;28\
    601 -2;28856 -2;32380 -2;32486 -2;32911 -2;33038 -2;35054 -1;35105 -1;35353 -1;35414 -1;35506 \
    -1;35551 -1;35589 -1;35622 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07331 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-51127) 8388608, degreeTerms% "07331 1;0733\
    2 -1;24202 -1;24609 -1;25203 -1;25280 -1;27559 -2;27695 -2;28601 -2;28856 -2;32380 -1;3248\
    6 -1;32911 -1;33038 -1;32546 -1;34708 -1;34807 -1;34843 -1;35054 -2;35105 -2;35353 -2;3541\
    4 -2;35506 -1;35551 -1;35589 -1;35622 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07332 B08640.123;24202 B08640.124;24609 B08640.74;25203 B08640.102;25280 B08640.75;27559 \
      B08640.117;27695 B08640.133;28601 B08640.103;28856 B08640.77;27559 B08640.125;27695 B086\
      40.136;28601 B08640.104;28856 B08640.79;32380 B08640.118;32486 B08640.80;32911 B08640.10\
      5;33038 B08640.81;32546 B08640.126;34708 B08640.130;34807 B08640.110;34843 B08640.91;350\
      54 B08640.121;35105 B08640.92;35353 B08640.111;35414 B08640.93;35054 B08640.127;35105 B0\
      8640.94;35353 B08640.112;35414 B08640.95;35506 B08640.122;35551 B08640.96;35589 B08640.1\
      13;35622 B08640.97"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-51127) 8388608, degreeTerms% "07331 1;0733\
    2 -1;24202 -1;24609 -1;25203 -1;25280 -1;27559 -2;27695 -2;28601 -2;28856 -2;32380 -1;3248\
    6 -1;32911 -1;33038 -1;32546 -1;34708 -1;34807 -1;34843 -1;35054 -2;35105 -2;35353 -2;3541\
    4 -2;35506 -1;35551 -1;35589 -1;35622 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07336 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-37645) 4194304, degreeTerms% "07336 1;0734\
    2 -1;16842 -1;17504 -1;19927 -1;20326 -1;19933 -1;20339 -1;23597 -1;23888 -1;24601 -1;2527\
    9 -1;27692 -1;28855 -1;27704 -1;28875 -1;32487 -1;33039 -1;24610 -1;25281 -1;27694 -1;2885\
    7 -1;27711 -1;28884 -1;32488 -1;33040 -1;34702 -1;34844 -1;35106 -1;35415 -1;35112 -1;3542\
    2 -1;35552 -1;35623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07342 B08640.65;16842 B08640.66;17504 B08640.67;19927 B08640.132;20326 B08640.69;19933 B0\
      8640.70;20339 B08640.71;23597 B08640.72;23888 B08640.73;24601 B08640.138;25279 B08640.75\
      \x3b27692 B08640.133;28855 B08640.77;27704 B08640.136;28875 B08640.79;32487 B08640.80;33\
      039 B08640.81;24610 B08640.139;25281 B08640.83;27694 B08640.134;28857 B08640.85;27711 B0\
      8640.86;28884 B08640.87;32488 B08640.88;33040 B08640.89;34702 B08640.130;34844 B08640.91\
      \x3b35106 B08640.92;35415 B08640.93;35112 B08640.94;35422 B08640.95;35552 B08640.96;3562\
      3 B08640.97"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07336 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-230127) 16777216, degreeTerms% "07336 1;07\
    341 -1;17315 -1;17504 -1;20176 -1;20326 -1;20182 -1;20339 -1;23812 -1;23888 -1;25202 -1;25\
    279 -1;28600 -1;28855 -1;28610 -1;28875 -1;32912 -1;33039 -1;25204 -1;25281 -1;28602 -1;28\
    857 -1;28619 -1;28884 -1;32913 -1;33040 -1;34808 -1;34844 -1;35354 -1;35415 -1;35361 -1;35\
    422 -1;35590 -1;35623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07341 B08640.65;17315 B08640.98;17504 B08640.67;20176 B08640.99;20326 B08640.69;20182 B08\
      640.100;20339 B08640.71;23812 B08640.101;23888 B08640.73;25202 B08640.102;25279 B08640.7\
      5;28600 B08640.103;28855 B08640.77;28610 B08640.104;28875 B08640.79;32912 B08640.105;330\
      39 B08640.81;25204 B08640.106;25281 B08640.83;28602 B08640.107;28857 B08640.85;28619 B08\
      640.108;28884 B08640.87;32913 B08640.109;33040 B08640.89;34808 B08640.110;34844 B08640.9\
      1;35354 B08640.111;35415 B08640.93;35361 B08640.112;35422 B08640.95;35590 B08640.113;356\
      23 B08640.97"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07336 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-442423) 33554432, degreeTerms% "07336 1;07\
    340 -1;19408 -1;19927 -1;20176 -1;20326 -1;23555 -1;23597 -1;23812 -1;23888 -1;27557 -1;27\
    692 -1;28600 -1;28855 -1;32381 -1;32487 -1;32912 -1;33039 -1;27558 -1;27694 -1;28602 -1;28\
    857 -1;32382 -1;32488 -1;32913 -1;33040 -1;35055 -1;35106 -1;35354 -1;35415 -1;35507 -1;35\
    552 -1;35590 -1;35623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07340 B08640.65;19408 B08640.115;19927 B08640.132;20176 B08640.99;20326 B08640.69;23555 B08640\
    .116;23597 B08640.72;23812 B08640.101;23888 B08640.73;27557 B08640.117;27692 B08640.133;28600 \
    B08640.103;28855 B08640.77;32381 B08640.118;32487 B08640.80;32912 B08640.105;33039 B08640.81;2\
    7558 B08640.119;27694 B08640.134;28602 B08640.107;28857 B08640.85;32382 B08640.120;32488 B0864\
    0.88;32913 B08640.109;33040 B08640.89;35055 B08640.121;35106 B08640.92;35354 B08640.111;35415 \
    B08640.93;35507 B08640.122;35552 B08640.96;35590 B08640.113;35623 B08640.97"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07336 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-454721) 33554432, degreeTerms% "07336 1;07\
    339 -1;19428 -1;19933 -1;20182 -1;20339 -1;23555 -1;23597 -1;23812 -1;23888 -1;27576 -1;27\
    704 -1;28610 -1;28875 -1;32381 -1;32487 -1;32912 -1;33039 -1;27583 -1;27711 -1;28619 -1;28\
    884 -1;32382 -1;32488 -1;32913 -1;33040 -1;35061 -1;35112 -1;35361 -1;35422 -1;35507 -1;35\
    552 -1;35590 -1;35623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07339 B08640.65;19428 B08640.128;19933 B08640.70;20182 B08640.100;20339 B08640.71;23555 B08640\
    .116;23597 B08640.72;23812 B08640.101;23888 B08640.73;27576 B08640.125;27704 B08640.136;28610 \
    B08640.104;28875 B08640.79;32381 B08640.118;32487 B08640.80;32912 B08640.105;33039 B08640.81;2\
    7583 B08640.129;27711 B08640.86;28619 B08640.108;28884 B08640.87;32382 B08640.120;32488 B08640\
    .88;32913 B08640.109;33040 B08640.89;35061 B08640.127;35112 B08640.94;35361 B08640.112;35422 B\
    08640.95;35507 B08640.122;35552 B08640.96;35590 B08640.113;35623 B08640.97"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07336 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-808511) 67108864, degreeTerms% "07336 1;07\
    338 -1;24179 -1;24601 -1;25202 -1;25279 -1;27557 -1;27692 -1;28600 -1;28855 -1;27576 -1;27\
    704 -1;28610 -1;28875 -1;32381 -1;32487 -1;32912 -1;33039 -1;32530 -1;34702 -1;34808 -1;34\
    844 -1;35055 -1;35106 -1;35354 -1;35415 -1;35061 -1;35112 -1;35361 -1;35422 -1;35507 -1;35\
    552 -1;35590 -1;35623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07338 B08640.65;24179 B08640.124;24601 B08640.138;25202 B08640.102;25279 B08640.75;27557 \
      B08640.117;27692 B08640.133;28600 B08640.103;28855 B08640.77;27576 B08640.125;27704 B086\
      40.136;28610 B08640.104;28875 B08640.79;32381 B08640.118;32487 B08640.80;32912 B08640.10\
      5;33039 B08640.81;32530 B08640.126;34702 B08640.130;34808 B08640.110;34844 B08640.91;350\
      55 B08640.121;35106 B08640.92;35354 B08640.111;35415 B08640.93;35061 B08640.127;35112 B0\
      8640.94;35361 B08640.112;35422 B08640.95;35507 B08640.122;35552 B08640.96;35590 B08640.1\
      13;35623 B08640.97"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07336 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1130957) 67108864, degreeTerms% "07336 1;0\
    7337 -1;24203 -1;24610 -1;25204 -1;25281 -1;27558 -1;27694 -1;28602 -1;28857 -1;27583 -1;2\
    7711 -1;28619 -1;28884 -1;32382 -1;32488 -1;32913 -1;33040 -1;32530 -1;34702 -1;34808 -1;3\
    4844 -1;35055 -1;35106 -1;35354 -1;35415 -1;35061 -1;35112 -1;35361 -1;35422 -1;35507 -1;3\
    5552 -1;35590 -1;35623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07337 B08640.65;24203 B08640.131;24610 B08640.139;25204 B08640.106;25281 B08640.83;27558 \
      B08640.119;27694 B08640.134;28602 B08640.107;28857 B08640.85;27583 B08640.129;27711 B086\
      40.86;28619 B08640.108;28884 B08640.87;32382 B08640.120;32488 B08640.88;32913 B08640.109\
      \x3b33040 B08640.89;32530 B08640.126;34702 B08640.130;34808 B08640.110;34844 B08640.91;3\
      5055 B08640.121;35106 B08640.92;35354 B08640.111;35415 B08640.93;35061 B08640.127;35112 \
      B08640.94;35361 B08640.112;35422 B08640.95;35507 B08640.122;35552 B08640.96;35590 B08640\
      .113;35623 B08640.97"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08688
end
end
