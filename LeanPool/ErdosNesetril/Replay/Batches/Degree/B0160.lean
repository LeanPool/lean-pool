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
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows09600
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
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
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows10368
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0160 -/
section
/- ENReplay.Batches.Degree.B0160 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10240


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (17781) 262144, degreeTerms% "08589 1;08595 -1;17\
    776 -1;19525 -1;19528 -1;20941 -1;22695 -1;26741 -1;26743 -1;30759 -1;22899 -1;26994 -1;26996 \
    -1;30993 -1;30435 -1;36792 -1;36795 -1;37896 -1;32047 -1;32186 -1;32197 -1;33148 -1;38145 -1;3\
    8175 -1;38181 -1;38223 -1;38248 -1;38335 -1;38337 -1;38436 -1;38484 -1;38592 -1;38594 -1;3871\
    2 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08595 B10176.17;17776 B10176.18;19525 B10176.19;19528 B10176.20;20941 B10176.21;22695 B10176.2\
    2;26741 B10176.23;26743 B10176.24;30759 B10176.25;22899 B10176.26;26994 B10176.27;26996 B10176\
    .109;30993 B10176.29;30435 B10176.30;36792 B10176.31;36795 B10176.32;37896 B10176.33;32047 B10\
    176.34;32186 B10176.35;32197 B10176.36;33148 B10176.37;38145 B10176.97;38175 B10176.98;38181 B\
    10176.40;38223 B10176.41;38248 B10176.42;38335 B10176.43;38337 B10176.44;38436 B10176.45;3848\
    4 B10176.46;38592 B10176.47;38594 B10176.48;38712 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (335519) 33554432, degreeTerms% "08589 1;0859\
    4 -1;18137 -1;19525 -1;20029 -1;20941 -1;24733 -1;26741 -1;28127 -1;30759 -1;26507 -1;2699\
    4 -1;30873 -1;30993 -1;34740 -1;36792 -1;37860 -1;37896 -1;27529 -1;32186 -1;29693 -1;3314\
    8 -1;32252 -1;38175 -1;37029 -1;38223 -1;38281 -1;38335 -1;38385 -1;38436 -1;38526 -1;3859\
    2 -1;38651 -1;38712 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08594 B10176.17;18137 B10176.51;19525 B10176.19;20029 B10176.52;20941 B10176.21;24733 B10176.5\
    3;26741 B10176.23;28127 B10176.54;30759 B10176.25;26507 B10176.55;26994 B10176.27;30873 B10176\
    .56;30993 B10176.29;34740 B10176.57;36792 B10176.31;37860 B10176.58;37896 B10176.33;27529 B101\
    76.59;32186 B10176.35;29693 B10176.60;33148 B10176.37;32252 B10176.61;38175 B10176.98;37029 B1\
    0176.62;38223 B10176.41;38281 B10176.63;38335 B10176.43;38385 B10176.64;38436 B10176.45;38526 \
    B10176.65;38592 B10176.47;38651 B10176.66;38712 B10176.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (4751153) 33554432, degreeTerms% "08589 1;08593 -\
    1;18151 -1;19528 -1;20029 -1;20941 -1;24754 -1;26743 -1;28127 -1;30759 -1;26511 -1;26996 -1;30\
    873 -1;30993 -1;34748 -1;36795 -1;37860 -1;37896 -1;27543 -1;32197 -1;29693 -1;33148 -1;32254 \
    -1;38181 -1;37029 -1;38223 -1;38282 -1;38337 -1;38385 -1;38436 -1;38527 -1;38594 -1;38651 -1;3\
    8712 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08593 B10176.17;18151 B10176.105;19528 B10176.20;20029 B10176.52;20941 B10176.21;24754 B10176.\
    68;26743 B10176.24;28127 B10176.54;30759 B10176.25;26511 B10176.76;26996 B10176.109;30873 B101\
    76.56;30993 B10176.29;34748 B10176.70;36795 B10176.32;37860 B10176.58;37896 B10176.33;27543 B1\
    0176.80;32197 B10176.36;29693 B10176.60;33148 B10176.37;32254 B10176.72;38181 B10176.40;37029 \
    B10176.62;38223 B10176.41;38282 B10176.113;38337 B10176.44;38385 B10176.64;38436 B10176.45;385\
    27 B10176.112;38594 B10176.48;38651 B10176.66;38712 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-6046549) 67108864, degreeTerms% "08589 1;08\
    592 -1;21662 -1;22695 -1;24733 -1;26741 -1;24754 -1;26743 -1;28127 -1;30759 -1;25078 -1;30\
    435 -1;34740 -1;36792 -1;34748 -1;36795 -1;37860 -1;37896 -1;23542 -1;38145 -1;32252 -1;38\
    175 -1;32254 -1;38181 -1;37029 -1;38223 -1;32360 -1;38484 -1;38526 -1;38592 -1;38527 -1;38\
    594 -1;38651 -1;38712 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08592 B10176.17;21662 B10176.67;22695 B10176.22;24733 B10176.53;26741 B10176.23;24754 B10176.6\
    8;26743 B10176.24;28127 B10176.54;30759 B10176.25;25078 B10176.69;30435 B10176.30;34740 B10176\
    .57;36792 B10176.31;34748 B10176.70;36795 B10176.32;37860 B10176.58;37896 B10176.33;23542 B101\
    76.71;38145 B10176.97;32252 B10176.61;38175 B10176.98;32254 B10176.72;38181 B10176.40;37029 B1\
    0176.62;38223 B10176.41;32360 B10176.73;38484 B10176.46;38526 B10176.65;38592 B10176.47;38527 \
    B10176.112;38594 B10176.48;38651 B10176.66;38712 B10176.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1071117) 67108864, degreeTerms% "08589 1;08591 -\
    1;21907 -1;22899 -1;26507 -1;26994 -1;26511 -1;26996 -1;30873 -1;30993 -1;25078 -1;30435 -1;34\
    740 -1;36792 -1;34748 -1;36795 -1;37860 -1;37896 -1;31294 -1;38248 -1;38281 -1;38335 -1;38282 \
    -1;38337 -1;38385 -1;38436 -1;32360 -1;38484 -1;38526 -1;38592 -1;38527 -1;38594 -1;38651 -1;3\
    8712 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08591 B10176.17;21907 B10176.75;22899 B10176.26;26507 B10176.55;26994 B10176.27;26511 B10176.7\
    6;26996 B10176.109;30873 B10176.56;30993 B10176.29;25078 B10176.69;30435 B10176.30;34740 B1017\
    6.57;36792 B10176.31;34748 B10176.70;36795 B10176.32;37860 B10176.58;37896 B10176.33;31294 B10\
    176.81;38248 B10176.42;38281 B10176.63;38335 B10176.43;38282 B10176.113;38337 B10176.44;38385 \
    B10176.64;38436 B10176.45;32360 B10176.73;38484 B10176.46;38526 B10176.65;38592 B10176.47;3852\
    7 B10176.112;38594 B10176.48;38651 B10176.66;38712 B10176.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (430703) 4194304, degreeTerms% "08589 1;0859\
    0 -1;22659 -1;32047 -1;27529 -1;32186 -1;27543 -1;32197 -1;29693 -1;33148 -1;23542 -1;3814\
    5 -1;32252 -1;38175 -1;32254 -1;38181 -1;37029 -1;38223 -1;31294 -1;38248 -1;38281 -1;3833\
    5 -1;38282 -1;38337 -1;38385 -1;38436 -1;32360 -1;38484 -1;38526 -1;38592 -1;38527 -1;3859\
    4 -1;38651 -1;38712 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08590 B10176.17;22659 B10176.79;32047 B10176.34;27529 B10176.59;32186 B10176.35;27543 B10176.8\
    0;32197 B10176.36;29693 B10176.60;33148 B10176.37;23542 B10176.71;38145 B10176.97;32252 B10176\
    .61;38175 B10176.98;32254 B10176.72;38181 B10176.40;37029 B10176.62;38223 B10176.41;31294 B101\
    76.81;38248 B10176.42;38281 B10176.63;38335 B10176.43;38282 B10176.113;38337 B10176.44;38385 B\
    10176.64;38436 B10176.45;32360 B10176.73;38484 B10176.46;38526 B10176.65;38592 B10176.47;3852\
    7 B10176.112;38594 B10176.48;38651 B10176.66;38712 B10176.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00525 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-408345) 67108864, degreeTerms% "00525 1;00531 -\
    1;01449 -1;01752 -1;02791 -1;03277 -1;02786 -1;03275 -1;03521 -1;03642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00531 B10176.116;01449 B10176.117;01752 B10176.118;02786 B10176.119;03275 B10176.120;02791 B10\
    176.121;03277 B10176.122;03521 B10176.123;03642 B10176.124"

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

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-408345) 67108864, degreeTerms% "00525 1;00531 -\
    1;01449 -1;01752 -1;02791 -1;03277 -1;02786 -1;03275 -1;03521 -1;03642 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00525 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1770581) 67108864, degreeTerms% "00525 1;00526 \
    -1;02213 -1;02791 -2;03277 -1;03269 -1;03521 -2;03642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00526 B10176.125;02213 B10176.126;02791 B10176.121;02791 B10176.127;03277 B10176.122;03269 B10\
    176.128;03521 B10176.123;03521 B10176.129;03642 B10176.124"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00525 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-171661) 67108864, degreeTerms% "00525 1;00528 -\
    1;02205 -1;02786 -2;03275 -1;03269 -1;03521 -2;03642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00528 B10176.125;02205 B10176.130;02786 B10176.119;02786 B10176.131;03275 B10176.120;03269 B10\
    176.128;03521 B10176.123;03521 B10176.129;03642 B10176.124"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02203 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-861087) 67108864, degreeTerms% "02203 1;02204 \
    -1;08601 -1;09803 -2;10974 -1;12424 -1;12588 -2;13391 -1;12827 -1;13600 -2;14026 -1;13025 -1;1\
    3803 -2;14302 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02204 B10176.0;08601 B10176.82;12424 B10176.132;09803 B10176.84;12588 B10176.85;09803 B10176.8\
    6;12588 B10176.87;10974 B10176.88;13391 B10176.89;12827 B10176.9;13025 B10176.10;13600 B10176.\
    133;13803 B10176.134;13600 B10176.135;13803 B10176.136;14026 B10176.15;14302 B10176.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02203 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-63607) 8388608, degreeTerms% "02203 1;0220\
    9 -1;05264 -1;09803 -1;07476 -1;10974 -1;06586 -1;12588 -1;09029 -1;13391 -1;08839 -1;1360\
    0 -1;12085 -1;14026 -1;09319 -1;13803 -1;12199 -1;14302 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02209 B10176.90;05264 B10176.91;06586 B10176.92;07476 B10176.93;09029 B10176.94;08839 B10\
      176.3;09319 B10176.4;12085 B10176.7;12199 B10176.8;09803 B10176.84;12588 B10176.85;1097\
      4 B10176.88;13391 B10176.89;13600 B10176.133;13803 B10176.134;14026 B10176.15;14302 B101\
      76.16"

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
noncomputable def row12 : WeightedRow := ⟨mkRat (-63607) 8388608, degreeTerms% "02203 1;0220\
    9 -1;05264 -1;09803 -1;07476 -1;10974 -1;06586 -1;12588 -1;09029 -1;13391 -1;08839 -1;1360\
    0 -1;12085 -1;14026 -1;09319 -1;13803 -1;12199 -1;14302 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02203 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (373169) 67108864, degreeTerms% "02203 1;02214 -\
    1;04621 -1;12424 -1;06586 -2;12588 -2;09029 -1;13391 -1;06806 -1;13025 -1;09319 -2;13803 -2;12\
    199 -1;14302 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02214 B10176.0;04621 B10176.137;06586 B10176.92;06586 B10176.96;09029 B10176.94;06806 B10\
      176.2;09319 B10176.4;09319 B10176.6;12199 B10176.8;12424 B10176.132;12588 B10176.85;1258\
      8 B10176.87;13391 B10176.89;13025 B10176.10;13803 B10176.134;13803 B10176.136;14302 B101\
      76.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02203 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-32773) 67108864, degreeTerms% "02203 1;02206 -\
    1;05881 -1;12827 -1;08839 -2;13600 -2;12085 -1;14026 -1;06806 -1;13025 -1;09319 -2;13803 -2;12\
    199 -1;14302 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02206 B10176.0;05881 B10176.1;06806 B10176.2;08839 B10176.3;09319 B10176.4;08839 B10176.5;0931\
    9 B10176.6;12085 B10176.7;12199 B10176.8;12827 B10176.9;13025 B10176.10;13600 B10176.133;1380\
    3 B10176.134;13600 B10176.135;13803 B10176.136;14026 B10176.15;14302 B10176.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08596 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-548431) 67108864, degreeTerms% "08596 1;08601 \
    -1;17777 -1;19529 -2;20942 -1;22705 -1;26745 -2;30761 -1;22912 -1;26998 -2;30996 -1;30455 -1;3\
    6804 -2;37915 -1;32032 -1;32155 -2;33119 -1;38131 -1;38146 -2;38224 -1;38250 -1;38338 -2;3843\
    7 -1;38485 -1;38595 -2;38713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08601 B10176.17;17777 B10176.18;19529 B10176.19;19529 B10176.20;20942 B10176.21;22705 B10176.2\
    2;26745 B10176.23;26745 B10176.24;30761 B10176.25;22912 B10176.26;26998 B10176.108;26998 B1017\
    6.109;30996 B10176.29;30455 B10176.30;36804 B10176.114;36804 B10176.115;37915 B10176.33;32032 \
    B10176.34;32155 B10176.35;32155 B10176.36;33119 B10176.37;38131 B10176.97;38146 B10176.98;3814\
    6 B10176.99;38224 B10176.41;38250 B10176.42;38338 B10176.43;38338 B10176.44;38437 B10176.45;38\
    485 B10176.46;38595 B10176.47;38595 B10176.48;38713 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10240
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10256


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08596 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-66397) 8388608, degreeTerms% "08596 1;0860\
    0 -1;18119 -1;19529 -1;20013 -1;20942 -1;24720 -1;26745 -1;28101 -1;30761 -1;26521 -1;2699\
    8 -1;30876 -1;30996 -1;34741 -1;36804 -1;37861 -1;37915 -1;27510 -1;32155 -1;29677 -1;3311\
    9 -1;32255 -1;38146 -1;37009 -1;38224 -1;38283 -1;38338 -1;38386 -1;38437 -1;38528 -1;3859\
    5 -1;38652 -1;38713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08600 B10176.50;18119 B10176.51;19529 B10176.19;20013 B10176.52;20942 B10176.21;24720 B10176.5\
    3;26745 B10176.23;28101 B10176.54;30761 B10176.25;26521 B10176.55;26998 B10176.108;30876 B1017\
    6.56;30996 B10176.29;34741 B10176.57;36804 B10176.114;37861 B10176.58;37915 B10176.33;27510 B1\
    0176.59;32155 B10176.35;29677 B10176.60;33119 B10176.37;32255 B10176.61;38146 B10176.98;37009 \
    B10176.62;38224 B10176.41;38283 B10176.110;38338 B10176.43;38386 B10176.64;38437 B10176.45;385\
    28 B10176.111;38595 B10176.47;38652 B10176.66;38713 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-66397) 8388608, degreeTerms% "08596 1;0860\
    0 -1;18119 -1;19529 -1;20013 -1;20942 -1;24720 -1;26745 -1;28101 -1;30761 -1;26521 -1;2699\
    8 -1;30876 -1;30996 -1;34741 -1;36804 -1;37861 -1;37915 -1;27510 -1;32155 -1;29677 -1;3311\
    9 -1;32255 -1;38146 -1;37009 -1;38224 -1;38283 -1;38338 -1;38386 -1;38437 -1;38528 -1;3859\
    5 -1;38652 -1;38713 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08596 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-232659) 33554432, degreeTerms% "08596 1;08599 -\
    1;21663 -1;22705 -1;24720 -2;26745 -2;28101 -1;30761 -1;25085 -1;30455 -1;34741 -2;36804 -2;37\
    861 -1;37915 -1;23543 -1;38131 -1;32255 -2;38146 -2;37009 -1;38224 -1;32369 -1;38485 -1;38528 \
    -2;38595 -2;38652 -1;38713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08599 B10176.17;21663 B10176.67;22705 B10176.22;24720 B10176.53;26745 B10176.23;24720 B10176.6\
    8;26745 B10176.24;28101 B10176.54;30761 B10176.25;25085 B10176.69;30455 B10176.30;34741 B10176\
    .57;36804 B10176.114;34741 B10176.70;36804 B10176.115;37861 B10176.58;37915 B10176.33;23543 B1\
    0176.71;38131 B10176.97;32255 B10176.61;38146 B10176.98;32255 B10176.72;38146 B10176.99;37009 \
    B10176.62;38224 B10176.41;32369 B10176.73;38485 B10176.46;38528 B10176.111;38595 B10176.47;385\
    28 B10176.112;38595 B10176.48;38652 B10176.66;38713 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08596 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-20787) 2097152, degreeTerms% "08596 1;0859\
    8 -1;21926 -1;22912 -1;26521 -2;26998 -2;30876 -1;30996 -1;25085 -1;30455 -1;34741 -2;3680\
    4 -2;37861 -1;37915 -1;31309 -1;38250 -1;38283 -2;38338 -2;38386 -1;38437 -1;32369 -1;3848\
    5 -1;38528 -2;38595 -2;38652 -1;38713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08598 B10176.17;21926 B10176.75;22912 B10176.26;26521 B10176.55;26998 B10176.108;26521 B1\
      0176.76;26998 B10176.109;30876 B10176.56;30996 B10176.29;25085 B10176.69;30455 B10176.30\
      \x3b34741 B10176.57;36804 B10176.114;34741 B10176.70;36804 B10176.115;37861 B10176.58;37\
      915 B10176.33;31309 B10176.77;38250 B10176.42;38283 B10176.110;38338 B10176.43;38283 B10\
      176.113;38338 B10176.44;38386 B10176.64;38437 B10176.45;32369 B10176.73;38485 B10176.46;\
      38528 B10176.111;38595 B10176.47;38528 B10176.112;38595 B10176.48;38652 B10176.66;38713 \
      B10176.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08596 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-702687) 67108864, degreeTerms% "08596 1;08597 -\
    1;22674 -1;32032 -1;27510 -2;32155 -2;29677 -1;33119 -1;23543 -1;38131 -1;32255 -2;38146 -2;37\
    009 -1;38224 -1;31309 -1;38250 -1;38283 -2;38338 -2;38386 -1;38437 -1;32369 -1;38485 -1;38528 \
    -2;38595 -2;38652 -1;38713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08597 B10176.17;22674 B10176.79;32032 B10176.34;27510 B10176.59;32155 B10176.35;27510 B10176.8\
    0;32155 B10176.36;29677 B10176.60;33119 B10176.37;23543 B10176.71;38131 B10176.97;32255 B10176\
    .61;38146 B10176.98;32255 B10176.72;38146 B10176.99;37009 B10176.62;38224 B10176.41;31309 B101\
    76.77;38250 B10176.42;38283 B10176.110;38338 B10176.43;38283 B10176.113;38338 B10176.44;38386 \
    B10176.64;38437 B10176.45;32369 B10176.73;38485 B10176.46;38528 B10176.111;38595 B10176.47;385\
    28 B10176.112;38595 B10176.48;38652 B10176.66;38713 B10176.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-560783) 33554432, degreeTerms% "00544 1;00563 -\
    1;01468 -1;01763 -1;02810 -1;03292 -1;02841 -1;03308 -1;03551 -1;03668 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00563 B10176.125;01468 B10176.117;01763 B10176.138;02810 B10176.119;03292 B10176.120;02841 B10\
    176.121;03308 B10176.139;03551 B10176.123;03668 B10176.124"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1764791) 67108864, degreeTerms% "00544 1;00553 \
    -1;01505 -1;01763 -1;02867 -1;03292 -1;02883 -1;03308 -1;03564 -1;03668 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00553 B10176.125;01505 B10176.140;01763 B10176.138;02867 B10176.131;03292 B10176.120;02883 B10\
    176.127;03308 B10176.139;03564 B10176.129;03668 B10176.124"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-223351) 67108864, degreeTerms% "00544 1;00547 -\
    1;02101 -1;02810 -1;02867 -1;03292 -1;03212 -1;03551 -1;03564 -1;03668 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00547 B10176.125;02101 B10176.130;02810 B10176.119;02867 B10176.131;03292 B10176.120;03212 B10\
    176.128;03551 B10176.123;03564 B10176.129;03668 B10176.124"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-955281) 16777216, degreeTerms% "00544 1;00545 -\
    1;02221 -1;02841 -1;02883 -1;03308 -1;03212 -1;03551 -1;03564 -1;03668 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00545 B10176.125;02221 B10176.126;02841 B10176.121;02883 B10176.127;03308 B10176.139;03212 B10\
    176.128;03551 B10176.123;03564 B10176.129;03668 B10176.124"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02087 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1603427) 67108864, degreeTerms% "02087 1;02088 -\
    1;08608 -1;09810 -1;09831 -1;10980 -1;12390 -1;12595 -1;12616 -1;13396 -1;12790 -1;13506 -1;13\
    553 -1;13986 -1;12923 -1;13709 -1;13756 -1;14262 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02088 B10176.0;08608 B10176.82;12390 B10176.132;09810 B10176.84;12595 B10176.85;09831 B10176.8\
    6;12616 B10176.87;10980 B10176.88;13396 B10176.89;12790 B10176.9;12923 B10176.10;13506 B10176.\
    11;13709 B10176.12;13553 B10176.13;13756 B10176.14;13986 B10176.15;14262 B10176.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02087 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-871993) 67108864, degreeTerms% "02087 1;02097 \
    -1;05222 -1;09810 -1;07481 -1;10980 -1;06432 -1;12595 -1;08936 -1;13396 -1;08685 -1;13506 -1;1\
    2037 -1;13986 -1;09204 -1;13709 -1;12156 -1;14262 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02097 B10176.0;05222 B10176.91;06432 B10176.92;07481 B10176.93;08936 B10176.94;08685 B10176.3;\
    09204 B10176.4;12037 B10176.7;12156 B10176.8;09810 B10176.84;12595 B10176.85;10980 B10176.88;1\
    3396 B10176.89;13506 B10176.11;13709 B10176.12;13986 B10176.15;14262 B10176.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02087 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (47727) 67108864, degreeTerms% "02087 1;0209\
    3 -1;05285 -1;09831 -1;07481 -1;10980 -1;06481 -1;12616 -1;08936 -1;13396 -1;08734 -1;1355\
    3 -1;12037 -1;13986 -1;09245 -1;13756 -1;12156 -1;14262 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02093 B10176.0;05285 B10176.103;06481 B10176.96;07481 B10176.93;08936 B10176.94;08734 B10\
      176.5;09245 B10176.6;12037 B10176.7;12156 B10176.8;09831 B10176.86;12616 B10176.87;1098\
      0 B10176.88;13396 B10176.89;13553 B10176.13;13756 B10176.14;13986 B10176.15;14262 B10176\
      .16"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02087 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-667209) 67108864, degreeTerms% "02087 1;02102 \
    -1;04579 -1;12390 -1;06432 -1;12595 -1;06481 -1;12616 -1;08936 -1;13396 -1;06704 -1;12923 -1;0\
    9204 -1;13709 -1;09245 -1;13756 -1;12156 -1;14262 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02102 B10176.0;04579 B10176.137;06432 B10176.92;06481 B10176.96;08936 B10176.94;06704 B10\
      176.2;09204 B10176.4;09245 B10176.6;12156 B10176.8;12390 B10176.132;12595 B10176.85;1261\
      6 B10176.87;13396 B10176.89;12923 B10176.10;13709 B10176.12;13756 B10176.14;14262 B10176\
      .16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02087 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (37063) 33554432, degreeTerms% "02087 1;0209\
    0 -1;05858 -1;12790 -1;08685 -1;13506 -1;08734 -1;13553 -1;12037 -1;13986 -1;06704 -1;1292\
    3 -1;09204 -1;13709 -1;09245 -1;13756 -1;12156 -1;14262 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02090 B10176.0;05858 B10176.1;06704 B10176.2;08685 B10176.3;09204 B10176.4;08734 B10176.5;0924\
    5 B10176.6;12037 B10176.7;12156 B10176.8;12790 B10176.9;12923 B10176.10;13506 B10176.11;13709 \
    B10176.12;13553 B10176.13;13756 B10176.14;13986 B10176.15;14262 B10176.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2344131) 67108864, degreeTerms% "08602 1;0\
    8608 -1;17778 -1;19530 -1;19533 -1;20943 -1;22699 -1;26746 -1;26749 -1;30762 -1;22913 -1;2\
    7001 -1;27003 -1;30999 -1;30444 -1;36799 -1;36808 -1;37916 -1;32033 -1;32157 -1;32159 -1;3\
    3121 -1;38132 -1;38148 -1;38150 -1;38225 -1;38251 -1;38339 -1;38341 -1;38438 -1;38486 -1;3\
    8596 -1;38598 -1;38714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08608 B10176.17;17778 B10176.18;19530 B10176.19;19533 B10176.20;20943 B10176.21;22699 B10176.2\
    2;26746 B10176.23;26749 B10176.24;30762 B10176.25;22913 B10176.26;27001 B10176.108;27003 B1017\
    6.109;30999 B10176.29;30444 B10176.30;36799 B10176.31;36808 B10176.115;37916 B10176.33;32033 B\
    10176.34;32157 B10176.35;32159 B10176.36;33121 B10176.37;38132 B10176.97;38148 B10176.98;3815\
    0 B10176.99;38225 B10176.41;38251 B10176.141;38339 B10176.43;38341 B10176.44;38438 B10176.45;3\
    8486 B10176.46;38596 B10176.47;38598 B10176.48;38714 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-774723) 33554432, degreeTerms% "08602 1;08\
    607 -1;18120 -1;19530 -1;20014 -1;20943 -1;24712 -1;26746 -1;28102 -1;30762 -1;26522 -1;27\
    001 -1;30878 -1;30999 -1;34720 -1;36799 -1;37863 -1;37916 -1;27511 -1;32157 -1;29678 -1;33\
    121 -1;32216 -1;38148 -1;37010 -1;38225 -1;38263 -1;38339 -1;38387 -1;38438 -1;38502 -1;38\
    596 -1;38653 -1;38714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08607 B10176.17;18120 B10176.51;19530 B10176.19;20014 B10176.52;20943 B10176.21;24712 B10176.5\
    3;26746 B10176.23;28102 B10176.54;30762 B10176.25;26522 B10176.55;27001 B10176.108;30878 B1017\
    6.56;30999 B10176.29;34720 B10176.57;36799 B10176.31;37863 B10176.58;37916 B10176.33;27511 B10\
    176.59;32157 B10176.35;29678 B10176.104;33121 B10176.37;32216 B10176.61;38148 B10176.98;37010 \
    B10176.62;38225 B10176.41;38263 B10176.63;38339 B10176.43;38387 B10176.64;38438 B10176.45;3850\
    2 B10176.65;38596 B10176.47;38653 B10176.66;38714 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10272


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (190067) 67108864, degreeTerms% "08602 1;0860\
    6 -1;18125 -1;19533 -1;20014 -1;20943 -1;24724 -1;26749 -1;28102 -1;30762 -1;26526 -1;2700\
    3 -1;30878 -1;30999 -1;34732 -1;36808 -1;37863 -1;37916 -1;27516 -1;32159 -1;29678 -1;3312\
    1 -1;32225 -1;38150 -1;37010 -1;38225 -1;38271 -1;38341 -1;38387 -1;38438 -1;38516 -1;3859\
    8 -1;38653 -1;38714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08606 B10176.17;18125 B10176.105;19533 B10176.20;20014 B10176.52;20943 B10176.21;24724 B10176.\
    68;26749 B10176.24;28102 B10176.54;30762 B10176.25;26526 B10176.76;27003 B10176.109;30878 B101\
    76.56;30999 B10176.29;34732 B10176.70;36808 B10176.115;37863 B10176.58;37916 B10176.33;27516 B\
    10176.80;32159 B10176.36;29678 B10176.104;33121 B10176.37;32225 B10176.72;38150 B10176.99;3701\
    0 B10176.62;38225 B10176.41;38271 B10176.78;38341 B10176.44;38387 B10176.64;38438 B10176.45;38\
    516 B10176.74;38598 B10176.48;38653 B10176.66;38714 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-83975) 8388608, degreeTerms% "08602 1;0860\
    5 -1;21653 -1;22699 -1;24712 -1;26746 -1;24724 -1;26749 -1;28102 -1;30762 -1;25069 -1;3044\
    4 -1;34720 -1;36799 -1;34732 -1;36808 -1;37863 -1;37916 -1;23530 -1;38132 -1;32216 -1;3814\
    8 -1;32225 -1;38150 -1;37010 -1;38225 -1;32340 -1;38486 -1;38502 -1;38596 -1;38516 -1;3859\
    8 -1;38653 -1;38714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08605 B10176.17;21653 B10176.67;22699 B10176.22;24712 B10176.53;26746 B10176.23;24724 B10176.6\
    8;26749 B10176.24;28102 B10176.54;30762 B10176.25;25069 B10176.69;30444 B10176.30;34720 B10176\
    .57;36799 B10176.31;34732 B10176.70;36808 B10176.115;37863 B10176.58;37916 B10176.33;23530 B10\
    176.71;38132 B10176.97;32216 B10176.61;38148 B10176.98;32225 B10176.72;38150 B10176.99;37010 B\
    10176.62;38225 B10176.41;32340 B10176.73;38486 B10176.46;38502 B10176.65;38596 B10176.47;3851\
    6 B10176.74;38598 B10176.48;38653 B10176.66;38714 B10176.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (309235) 67108864, degreeTerms% "08602 1;0860\
    4 -1;21925 -1;22913 -1;26522 -1;27001 -1;26526 -1;27003 -1;30878 -1;30999 -1;25069 -1;3044\
    4 -1;34720 -1;36799 -1;34732 -1;36808 -1;37863 -1;37916 -1;31305 -1;38251 -1;38263 -1;3833\
    9 -1;38271 -1;38341 -1;38387 -1;38438 -1;32340 -1;38486 -1;38502 -1;38596 -1;38516 -1;3859\
    8 -1;38653 -1;38714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08604 B10176.17;21925 B10176.75;22913 B10176.26;26522 B10176.55;27001 B10176.108;26526 B10176.\
    76;27003 B10176.109;30878 B10176.56;30999 B10176.29;25069 B10176.69;30444 B10176.30;34720 B101\
    76.57;36799 B10176.31;34732 B10176.70;36808 B10176.115;37863 B10176.58;37916 B10176.33;31305 B\
    10176.77;38251 B10176.141;38263 B10176.63;38339 B10176.43;38271 B10176.78;38341 B10176.44;3838\
    7 B10176.64;38438 B10176.45;32340 B10176.73;38486 B10176.46;38502 B10176.65;38596 B10176.47;38\
    516 B10176.74;38598 B10176.48;38653 B10176.66;38714 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-85211) 16777216, degreeTerms% "08602 1;0860\
    3 -1;22668 -1;32033 -1;27511 -1;32157 -1;27516 -1;32159 -1;29678 -1;33121 -1;23530 -1;3813\
    2 -1;32216 -1;38148 -1;32225 -1;38150 -1;37010 -1;38225 -1;31305 -1;38251 -1;38263 -1;3833\
    9 -1;38271 -1;38341 -1;38387 -1;38438 -1;32340 -1;38486 -1;38502 -1;38596 -1;38516 -1;3859\
    8 -1;38653 -1;38714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08603 B10176.17;22668 B10176.79;32033 B10176.34;27511 B10176.59;32157 B10176.35;27516 B10176.8\
    0;32159 B10176.36;29678 B10176.104;33121 B10176.37;23530 B10176.71;38132 B10176.97;32216 B1017\
    6.61;38148 B10176.98;32225 B10176.72;38150 B10176.99;37010 B10176.62;38225 B10176.41;31305 B10\
    176.77;38251 B10176.141;38263 B10176.63;38339 B10176.43;38271 B10176.78;38341 B10176.44;38387 \
    B10176.64;38438 B10176.45;32340 B10176.73;38486 B10176.46;38502 B10176.65;38596 B10176.47;3851\
    6 B10176.74;38598 B10176.48;38653 B10176.66;38714 B10176.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1692277) 67108864, degreeTerms% "00541 1;00561 \
    -1;01465 -1;01760 -1;02846 -1;03310 -1;02807 -1;03287 -1;03549 -1;03666 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00561 B10176.125;01465 B10176.117;01760 B10176.118;02807 B10176.119;03287 B10176.120;02846 B10\
    176.121;03310 B10176.122;03549 B10176.123;03666 B10176.124"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-558191) 33554432, degreeTerms% "00541 1;00551 -\
    1;01502 -1;01760 -1;02888 -1;03310 -1;02862 -1;03287 -1;03562 -1;03666 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00551 B10176.125;01502 B10176.140;01760 B10176.118;02862 B10176.131;03287 B10176.120;02888 B10\
    176.127;03310 B10176.122;03562 B10176.129;03666 B10176.124"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-10051161) 67108864, degreeTerms% "00541 1;0054\
    2 -1;02233 -1;02846 -1;02888 -1;03310 -1;03207 -1;03549 -1;03562 -1;03666 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00542 B10176.125;02233 B10176.126;02846 B10176.121;02888 B10176.127;03310 B10176.122;03207 B10\
    176.128;03549 B10176.123;03562 B10176.129;03666 B10176.124"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-52397) 33554432, degreeTerms% "00541 1;0054\
    5 -1;02089 -1;02807 -1;02862 -1;03287 -1;03207 -1;03549 -1;03562 -1;03666 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00545 B10176.125;02089 B10176.130;02807 B10176.119;02862 B10176.131;03287 B10176.120;03207 B10\
    176.128;03549 B10176.123;03562 B10176.129;03666 B10176.124"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02219 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-4667043) 67108864, degreeTerms% "02219 1;02220 \
    -1;08615 -1;09824 -1;09838 -1;10986 -1;12429 -1;12609 -1;12623 -1;13403 -1;12794 -1;13607 -1;1\
    3612 -1;14032 -1;13018 -1;13810 -1;13815 -1;14308 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02220 B10176.0;08615 B10176.82;12429 B10176.132;09824 B10176.84;12609 B10176.85;09838 B10176.8\
    6;12623 B10176.87;10986 B10176.88;13403 B10176.89;12794 B10176.106;13018 B10176.10;13607 B1017\
    6.11;13810 B10176.12;13612 B10176.135;13815 B10176.136;14032 B10176.15;14308 B10176.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02219 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-685749) 67108864, degreeTerms% "02219 1;02229 -\
    1;05271 -1;09824 -1;07488 -1;10986 -1;06593 -1;12609 -1;09042 -1;13403 -1;08811 -1;13607 -1;12\
    090 -1;14032 -1;09305 -1;13810 -1;12211 -1;14308 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02229 B10176.0;05271 B10176.91;06593 B10176.92;07488 B10176.93;09042 B10176.94;08811 B10176.3;\
    09305 B10176.4;12090 B10176.7;12211 B10176.8;09824 B10176.84;12609 B10176.85;10986 B10176.88;1\
    3403 B10176.89;13607 B10176.11;13810 B10176.12;14032 B10176.15;14308 B10176.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02219 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-75627) 33554432, degreeTerms% "02219 1;02225 -\
    1;05299 -1;09838 -1;07488 -1;10986 -1;06607 -1;12623 -1;09042 -1;13403 -1;08853 -1;13612 -1;12\
    090 -1;14032 -1;09332 -1;13815 -1;12211 -1;14308 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02225 B10176.0;05299 B10176.103;06607 B10176.96;07488 B10176.93;09042 B10176.94;08853 B10\
      176.5;09332 B10176.6;12090 B10176.7;12211 B10176.8;09838 B10176.86;12623 B10176.87;1098\
      6 B10176.88;13403 B10176.89;13612 B10176.135;13815 B10176.136;14032 B10176.15;14308 B101\
      76.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02219 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1581795) 67108864, degreeTerms% "02219 1;0\
    2234 -1;04626 -1;12429 -1;06593 -1;12609 -1;06607 -1;12623 -1;09042 -1;13403 -1;06787 -1;1\
    3018 -1;09305 -1;13810 -1;09332 -1;13815 -1;12211 -1;14308 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02234 B10176.0;04626 B10176.137;06593 B10176.92;06607 B10176.96;09042 B10176.94;06787 B10\
      176.2;09305 B10176.4;09332 B10176.6;12211 B10176.8;12429 B10176.132;12609 B10176.85;1262\
      3 B10176.87;13403 B10176.89;13018 B10176.10;13810 B10176.12;13815 B10176.136;14308 B1017\
      6.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02219 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-81017) 67108864, degreeTerms% "02219 1;02222 -\
    1;05859 -1;12794 -1;08811 -1;13607 -1;08853 -1;13612 -1;12090 -1;14032 -1;06787 -1;13018 -1;09\
    305 -1;13810 -1;09332 -1;13815 -1;12211 -1;14308 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02222 B10176.0;05859 B10176.107;06787 B10176.2;08811 B10176.3;09305 B10176.4;08853 B10176.5;09\
    332 B10176.6;12090 B10176.7;12211 B10176.8;12794 B10176.106;13018 B10176.10;13607 B10176.11;13\
    810 B10176.12;13612 B10176.135;13815 B10176.136;14032 B10176.15;14308 B10176.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-749079) 33554432, degreeTerms% "08609 1;08\
    615 -1;17779 -1;19531 -1;19534 -1;20944 -1;22706 -1;26748 -1;26750 -1;30763 -1;22906 -1;26\
    999 -1;27002 -1;30998 -1;30452 -1;36805 -1;36809 -1;37917 -1;32034 -1;32158 -1;32160 -1;33\
    122 -1;38133 -1;38149 -1;38151 -1;38226 -1;38251 -1;38340 -1;38342 -1;38439 -1;38487 -1;38\
    597 -1;38599 -1;38715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08615 B10176.17;17779 B10176.18;19531 B10176.19;19534 B10176.20;20944 B10176.21;22706 B10176.2\
    2;26748 B10176.23;26750 B10176.24;30763 B10176.25;22906 B10176.26;26999 B10176.108;27002 B1017\
    6.109;30998 B10176.29;30452 B10176.30;36805 B10176.31;36809 B10176.115;37917 B10176.33;32034 B\
    10176.34;32158 B10176.35;32160 B10176.36;33122 B10176.37;38133 B10176.97;38149 B10176.98;3815\
    1 B10176.99;38226 B10176.41;38251 B10176.42;38340 B10176.43;38342 B10176.44;38439 B10176.45;38\
    487 B10176.46;38597 B10176.47;38599 B10176.48;38715 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1486143) 16777216, degreeTerms% "08609 1;0\
    8614 -1;18121 -1;19531 -1;20015 -1;20944 -1;24721 -1;26748 -1;28104 -1;30763 -1;26515 -1;2\
    6999 -1;30877 -1;30998 -1;34738 -1;36805 -1;37864 -1;37917 -1;27512 -1;32158 -1;29679 -1;3\
    3122 -1;32256 -1;38149 -1;37011 -1;38226 -1;38284 -1;38340 -1;38388 -1;38439 -1;38529 -1;3\
    8597 -1;38654 -1;38715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08614 B10176.17;18121 B10176.51;19531 B10176.19;20015 B10176.52;20944 B10176.21;24721 B10176.5\
    3;26748 B10176.23;28104 B10176.54;30763 B10176.25;26515 B10176.55;26999 B10176.108;30877 B1017\
    6.56;30998 B10176.29;34738 B10176.57;36805 B10176.31;37864 B10176.58;37917 B10176.33;27512 B10\
    176.59;32158 B10176.35;29679 B10176.60;33122 B10176.37;32256 B10176.61;38149 B10176.98;37011 B\
    10176.62;38226 B10176.41;38284 B10176.110;38340 B10176.43;38388 B10176.64;38439 B10176.45;3852\
    9 B10176.111;38597 B10176.47;38654 B10176.66;38715 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (2186769) 67108864, degreeTerms% "08609 1;08\
    613 -1;18126 -1;19534 -1;20015 -1;20944 -1;24727 -1;26750 -1;28104 -1;30763 -1;26524 -1;27\
    002 -1;30877 -1;30998 -1;34743 -1;36809 -1;37864 -1;37917 -1;27517 -1;32160 -1;29679 -1;33\
    122 -1;32258 -1;38151 -1;37011 -1;38226 -1;38285 -1;38342 -1;38388 -1;38439 -1;38530 -1;38\
    599 -1;38654 -1;38715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08613 B10176.17;18126 B10176.105;19534 B10176.20;20015 B10176.52;20944 B10176.21;24727 B10176.\
    68;26750 B10176.24;28104 B10176.54;30763 B10176.25;26524 B10176.76;27002 B10176.109;30877 B101\
    76.56;30998 B10176.29;34743 B10176.70;36809 B10176.115;37864 B10176.58;37917 B10176.33;27517 B\
    10176.80;32160 B10176.36;29679 B10176.60;33122 B10176.37;32258 B10176.72;38151 B10176.99;3701\
    1 B10176.62;38226 B10176.41;38285 B10176.113;38342 B10176.44;38388 B10176.64;38439 B10176.45;3\
    8530 B10176.112;38599 B10176.48;38654 B10176.66;38715 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10288


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (23539) 67108864, degreeTerms% "08609 1;0861\
    2 -1;21664 -1;22706 -1;24721 -1;26748 -1;24727 -1;26750 -1;28104 -1;30763 -1;25079 -1;3045\
    2 -1;34738 -1;36805 -1;34743 -1;36809 -1;37864 -1;37917 -1;23544 -1;38133 -1;32256 -1;3814\
    9 -1;32258 -1;38151 -1;37011 -1;38226 -1;32366 -1;38487 -1;38529 -1;38597 -1;38530 -1;3859\
    9 -1;38654 -1;38715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08612 B10176.17;21664 B10176.67;22706 B10176.22;24721 B10176.53;26748 B10176.23;24727 B10176.6\
    8;26750 B10176.24;28104 B10176.54;30763 B10176.25;25079 B10176.69;30452 B10176.30;34738 B10176\
    .57;36805 B10176.31;34743 B10176.70;36809 B10176.115;37864 B10176.58;37917 B10176.33;23544 B10\
    176.71;38133 B10176.97;32256 B10176.61;38149 B10176.98;32258 B10176.72;38151 B10176.99;37011 B\
    10176.62;38226 B10176.41;32366 B10176.73;38487 B10176.46;38529 B10176.111;38597 B10176.47;3853\
    0 B10176.112;38599 B10176.48;38654 B10176.66;38715 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1092133) 33554432, degreeTerms% "08609 1;08\
    611 -1;21910 -1;22906 -1;26515 -1;26999 -1;26524 -1;27002 -1;30877 -1;30998 -1;25079 -1;30\
    452 -1;34738 -1;36805 -1;34743 -1;36809 -1;37864 -1;37917 -1;31305 -1;38251 -1;38284 -1;38\
    340 -1;38285 -1;38342 -1;38388 -1;38439 -1;32366 -1;38487 -1;38529 -1;38597 -1;38530 -1;38\
    599 -1;38654 -1;38715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08611 B10176.17;21910 B10176.75;22906 B10176.26;26515 B10176.55;26999 B10176.108;26524 B10176.\
    76;27002 B10176.109;30877 B10176.56;30998 B10176.29;25079 B10176.69;30452 B10176.30;34738 B101\
    76.57;36805 B10176.31;34743 B10176.70;36809 B10176.115;37864 B10176.58;37917 B10176.33;31305 B\
    10176.81;38251 B10176.42;38284 B10176.110;38340 B10176.43;38285 B10176.113;38342 B10176.44;383\
    88 B10176.64;38439 B10176.45;32366 B10176.73;38487 B10176.46;38529 B10176.111;38597 B10176.47;\
    38530 B10176.112;38599 B10176.48;38654 B10176.66;38715 B10176.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2227319) 67108864, degreeTerms% "08609 1;08\
    610 -1;22675 -1;32034 -1;27512 -1;32158 -1;27517 -1;32160 -1;29679 -1;33122 -1;23544 -1;38\
    133 -1;32256 -1;38149 -1;32258 -1;38151 -1;37011 -1;38226 -1;31305 -1;38251 -1;38284 -1;38\
    340 -1;38285 -1;38342 -1;38388 -1;38439 -1;32366 -1;38487 -1;38529 -1;38597 -1;38530 -1;38\
    599 -1;38654 -1;38715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08610 B10176.17;22675 B10176.79;32034 B10176.34;27512 B10176.59;32158 B10176.35;27517 B10176.8\
    0;32160 B10176.36;29679 B10176.60;33122 B10176.37;23544 B10176.71;38133 B10176.97;32256 B10176\
    .61;38149 B10176.98;32258 B10176.72;38151 B10176.99;37011 B10176.62;38226 B10176.41;31305 B101\
    76.81;38251 B10176.42;38284 B10176.110;38340 B10176.43;38285 B10176.113;38342 B10176.44;38388 \
    B10176.64;38439 B10176.45;32366 B10176.73;38487 B10176.46;38529 B10176.111;38597 B10176.47;385\
    30 B10176.112;38599 B10176.48;38654 B10176.66;38715 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1739685) 33554432, degreeTerms% "00579 1;00598 \
    -1;01526 -1;01779 -1;02795 -1;03341 -1;02927 -1;03465 -1;03527 -1;03705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00598 B10176.125;01526 B10176.117;01779 B10176.138;02795 B10176.142;03341 B10176.120;02927 B10\
    176.143;03465 B10176.139;03527 B10176.144;03705 B10176.124"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1334511) 33554432, degreeTerms% "00579 1;00588 \
    -1;01663 -1;01779 -1;03025 -1;03341 -1;03056 -1;03465 -1;03606 -1;03705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00588 B10176.125;01663 B10176.140;01779 B10176.138;03025 B10176.131;03341 B10176.120;03056 B10\
    176.127;03465 B10176.139;03606 B10176.129;03705 B10176.124"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-562101) 67108864, degreeTerms% "00579 1;00582 -\
    1;02043 -1;02795 -1;03025 -1;03341 -1;03104 -1;03527 -1;03606 -1;03705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00582 B10176.125;02043 B10176.130;02795 B10176.142;03025 B10176.131;03341 B10176.120;03104 B10\
    176.128;03527 B10176.144;03606 B10176.129;03705 B10176.124"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-336317) 67108864, degreeTerms% "00579 1;00580 -\
    1;02242 -1;02927 -1;03056 -1;03465 -1;03104 -1;03527 -1;03606 -1;03705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00580 B10176.125;02242 B10176.126;02927 B10176.143;03056 B10176.127;03465 B10176.139;03104 B10\
    176.128;03527 B10176.144;03606 B10176.129;03705 B10176.124"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02029 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (149) 67108864, degreeTerms% "02029 1;02030 -1;08\
    622 -1;09859 -1;09985 -1;10999 -1;12373 -1;12647 -1;12672 -1;13417 -1;12747 -1;13459 -1;13520 \
    -1;13966 -1;12875 -1;13662 -1;13723 -1;14242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02030 B10176.0;08622 B10176.82;12373 B10176.132;09859 B10176.84;12647 B10176.100;09985 B10176.\
    86;12672 B10176.101;10999 B10176.88;13417 B10176.102;12747 B10176.9;12875 B10176.10;13459 B101\
    76.11;13662 B10176.12;13520 B10176.13;13723 B10176.14;13966 B10176.15;14242 B10176.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02029 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-732253) 33554432, degreeTerms% "02029 1;02039 -\
    1;05215 -1;09859 -1;07499 -1;10999 -1;06404 -1;12647 -1;08909 -1;13417 -1;08657 -1;13459 -1;12\
    020 -1;13966 -1;09179 -1;13662 -1;12138 -1;14242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02039 B10176.0;05215 B10176.91;06404 B10176.92;07499 B10176.93;08909 B10176.94;08657 B10176.3;\
    09179 B10176.4;12020 B10176.7;12138 B10176.8;09859 B10176.84;12647 B10176.100;10999 B10176.88;\
    13417 B10176.102;13459 B10176.11;13662 B10176.12;13966 B10176.15;14242 B10176.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02029 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-200677) 67108864, degreeTerms% "02029 1;02035 -\
    1;05369 -1;09985 -1;07499 -1;10999 -1;06460 -1;12672 -1;08909 -1;13417 -1;08713 -1;13520 -1;12\
    020 -1;13966 -1;09218 -1;13723 -1;12138 -1;14242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02035 B10176.0;05369 B10176.103;06460 B10176.96;07499 B10176.93;08909 B10176.94;08713 B10\
      176.5;09218 B10176.6;12020 B10176.7;12138 B10176.8;09985 B10176.86;12672 B10176.101;1099\
      9 B10176.88;13417 B10176.102;13520 B10176.13;13723 B10176.14;13966 B10176.15;14242 B1017\
      6.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02029 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (96805) 8388608, degreeTerms% "02029 1;02044 -1;\
    04561 -1;12373 -1;06404 -1;12647 -1;06460 -1;12672 -1;08909 -1;13417 -1;06656 -1;12875 -1;0917\
    9 -1;13662 -1;09218 -1;13723 -1;12138 -1;14242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02044 B10176.0;04561 B10176.137;06404 B10176.92;06460 B10176.96;08909 B10176.94;06656 B10\
      176.2;09179 B10176.4;09218 B10176.6;12138 B10176.8;12373 B10176.132;12647 B10176.100;126\
      72 B10176.101;13417 B10176.102;12875 B10176.10;13662 B10176.12;13723 B10176.14;14242 B10\
      176.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02029 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1453789) 67108864, degreeTerms% "02029 1;0\
    2032 -1;05822 -1;12747 -1;08657 -1;13459 -1;08713 -1;13520 -1;12020 -1;13966 -1;06656 -1;1\
    2875 -1;09179 -1;13662 -1;09218 -1;13723 -1;12138 -1;14242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02032 B10176.0;05822 B10176.1;06656 B10176.2;08657 B10176.3;09179 B10176.4;08713 B10176.5;0921\
    8 B10176.6;12020 B10176.7;12138 B10176.8;12747 B10176.9;12875 B10176.10;13459 B10176.11;13662 \
    B10176.12;13520 B10176.13;13723 B10176.14;13966 B10176.15;14242 B10176.16"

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
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3544591) 67108864, degreeTerms% "08616 1;0\
    8622 -1;17780 -1;19535 -1;19547 -1;20945 -1;22696 -1;26752 -1;26767 -1;30765 -1;22914 -1;2\
    7005 -1;27012 -1;31013 -1;30438 -1;36796 -1;36813 -1;37918 -1;32038 -1;32174 -1;32189 -1;3\
    3137 -1;38137 -1;38162 -1;38176 -1;38227 -1;38252 -1;38343 -1;38350 -1;38440 -1;38488 -1;3\
    8600 -1;38607 -1;38716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08622 B10176.17;17780 B10176.18;19535 B10176.19;19547 B10176.20;20945 B10176.21;22696 B10176.2\
    2;26752 B10176.23;26767 B10176.24;30765 B10176.25;22914 B10176.26;27005 B10176.27;27012 B10176\
    .109;31013 B10176.29;30438 B10176.30;36796 B10176.31;36813 B10176.32;37918 B10176.33;32038 B10\
    176.34;32174 B10176.35;32189 B10176.36;33137 B10176.37;38137 B10176.97;38162 B10176.98;38176 B\
    10176.99;38227 B10176.41;38252 B10176.141;38343 B10176.43;38350 B10176.44;38440 B10176.45;3848\
    8 B10176.46;38600 B10176.47;38607 B10176.48;38716 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1079653) 33554432, degreeTerms% "08616 1;08\
    621 -1;18127 -1;19535 -1;20018 -1;20945 -1;24711 -1;26752 -1;28108 -1;30765 -1;26527 -1;27\
    005 -1;30887 -1;31013 -1;34716 -1;36796 -1;37867 -1;37918 -1;27519 -1;32174 -1;29682 -1;33\
    137 -1;32210 -1;38162 -1;37015 -1;38227 -1;38256 -1;38343 -1;38389 -1;38440 -1;38494 -1;38\
    600 -1;38655 -1;38716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08621 B10176.17;18127 B10176.51;19535 B10176.19;20018 B10176.52;20945 B10176.21;24711 B10176.5\
    3;26752 B10176.23;28108 B10176.54;30765 B10176.25;26527 B10176.55;27005 B10176.27;30887 B10176\
    .56;31013 B10176.29;34716 B10176.57;36796 B10176.31;37867 B10176.58;37918 B10176.33;27519 B101\
    76.59;32174 B10176.35;29682 B10176.104;33137 B10176.37;32210 B10176.61;38162 B10176.98;37015 B\
    10176.62;38227 B10176.41;38256 B10176.63;38343 B10176.43;38389 B10176.64;38440 B10176.45;3849\
    4 B10176.65;38600 B10176.47;38655 B10176.66;38716 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (109151) 16777216, degreeTerms% "08616 1;08620 -\
    1;18152 -1;19547 -1;20018 -1;20945 -1;24746 -1;26767 -1;28108 -1;30765 -1;26541 -1;27012 -1;30\
    887 -1;31013 -1;34729 -1;36813 -1;37867 -1;37918 -1;27549 -1;32189 -1;29682 -1;33137 -1;32220 \
    -1;38176 -1;37015 -1;38227 -1;38266 -1;38350 -1;38389 -1;38440 -1;38511 -1;38607 -1;38655 -1;3\
    8716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08620 B10176.17;18152 B10176.105;19547 B10176.20;20018 B10176.52;20945 B10176.21;24746 B10176.\
    68;26767 B10176.24;28108 B10176.54;30765 B10176.25;26541 B10176.76;27012 B10176.109;30887 B101\
    76.56;31013 B10176.29;34729 B10176.70;36813 B10176.32;37867 B10176.58;37918 B10176.33;27549 B1\
    0176.80;32189 B10176.36;29682 B10176.104;33137 B10176.37;32220 B10176.72;38176 B10176.99;3701\
    5 B10176.62;38227 B10176.41;38266 B10176.78;38350 B10176.44;38389 B10176.64;38440 B10176.45;38\
    511 B10176.74;38607 B10176.48;38655 B10176.66;38716 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-229177) 8388608, degreeTerms% "08616 1;08619 -\
    1;21649 -1;22696 -1;24711 -1;26752 -1;24746 -1;26767 -1;28108 -1;30765 -1;25062 -1;30438 -1;34\
    716 -1;36796 -1;34729 -1;36813 -1;37867 -1;37918 -1;23526 -1;38137 -1;32210 -1;38162 -1;32220 \
    -1;38176 -1;37015 -1;38227 -1;32331 -1;38488 -1;38494 -1;38600 -1;38511 -1;38607 -1;38655 -1;3\
    8716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08619 B10176.17;21649 B10176.67;22696 B10176.22;24711 B10176.53;26752 B10176.23;24746 B10176.6\
    8;26767 B10176.24;28108 B10176.54;30765 B10176.25;25062 B10176.69;30438 B10176.30;34716 B10176\
    .57;36796 B10176.31;34729 B10176.70;36813 B10176.32;37867 B10176.58;37918 B10176.33;23526 B101\
    76.71;38137 B10176.97;32210 B10176.61;38162 B10176.98;32220 B10176.72;38176 B10176.99;37015 B1\
    0176.62;38227 B10176.41;32331 B10176.73;38488 B10176.46;38494 B10176.65;38600 B10176.47;38511 \
    B10176.74;38607 B10176.48;38655 B10176.66;38716 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10288
end
end

/- ENReplay.Batches.Degree.B0161 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10304


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (735531) 67108864, degreeTerms% "08616 1;0861\
    8 -1;21923 -1;22914 -1;26527 -1;27005 -1;26541 -1;27012 -1;30887 -1;31013 -1;25062 -1;3043\
    8 -1;34716 -1;36796 -1;34729 -1;36813 -1;37867 -1;37918 -1;31299 -1;38252 -1;38256 -1;3834\
    3 -1;38266 -1;38350 -1;38389 -1;38440 -1;32331 -1;38488 -1;38494 -1;38600 -1;38511 -1;3860\
    7 -1;38655 -1;38716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08618 B10176.17;21923 B10176.75;22914 B10176.26;26527 B10176.55;27005 B10176.27;26541 B10176.7\
    6;27012 B10176.109;30887 B10176.56;31013 B10176.29;25062 B10176.69;30438 B10176.30;34716 B1017\
    6.57;36796 B10176.31;34729 B10176.70;36813 B10176.32;37867 B10176.58;37918 B10176.33;31299 B10\
    176.77;38252 B10176.141;38256 B10176.63;38343 B10176.43;38266 B10176.78;38350 B10176.44;38389 \
    B10176.64;38440 B10176.45;32331 B10176.73;38488 B10176.46;38494 B10176.65;38600 B10176.47;3851\
    1 B10176.74;38607 B10176.48;38655 B10176.66;38716 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1588971) 33554432, degreeTerms% "08616 1;08\
    617 -1;22665 -1;32038 -1;27519 -1;32174 -1;27549 -1;32189 -1;29682 -1;33137 -1;23526 -1;38\
    137 -1;32210 -1;38162 -1;32220 -1;38176 -1;37015 -1;38227 -1;31299 -1;38252 -1;38256 -1;38\
    343 -1;38266 -1;38350 -1;38389 -1;38440 -1;32331 -1;38488 -1;38494 -1;38600 -1;38511 -1;38\
    607 -1;38655 -1;38716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08617 B10176.17;22665 B10176.79;32038 B10176.34;27519 B10176.59;32174 B10176.35;27549 B10176.8\
    0;32189 B10176.36;29682 B10176.104;33137 B10176.37;23526 B10176.71;38137 B10176.97;32210 B1017\
    6.61;38162 B10176.98;32220 B10176.72;38176 B10176.99;37015 B10176.62;38227 B10176.41;31299 B10\
    176.77;38252 B10176.141;38256 B10176.63;38343 B10176.43;38266 B10176.78;38350 B10176.44;38389 \
    B10176.64;38440 B10176.45;32331 B10176.73;38488 B10176.46;38494 B10176.65;38600 B10176.47;3851\
    1 B10176.74;38607 B10176.48;38655 B10176.66;38716 B10176.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1007847) 16777216, degreeTerms% "00611 1;00624 \
    -1;01544 -1;01794 -1;02829 -1;03378 -1;02822 -1;03373 -1;03540 -1;03719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00624 B10176.125;01544 B10176.117;01794 B10176.138;02822 B10176.142;03373 B10176.120;02829 B10\
    176.143;03378 B10176.139;03540 B10176.144;03719 B10176.124"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1449139) 16777216, degreeTerms% "00611 1;00617 \
    -1;01681 -1;01794 -1;03040 -1;03378 -1;03035 -1;03373 -1;03617 -1;03719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00617 B10176.125;01681 B10176.140;01794 B10176.138;03035 B10176.131;03373 B10176.120;03040 B10\
    176.127;03378 B10176.139;03617 B10176.129;03719 B10176.124"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4632887) 67108864, degreeTerms% "00611 1;00612 \
    -1;02122 -1;02829 -1;03040 -1;03378 -1;03157 -1;03540 -1;03617 -1;03719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00612 B10176.125;02122 B10176.126;02829 B10176.143;03040 B10176.127;03378 B10176.139;03157 B10\
    176.128;03540 B10176.144;03617 B10176.129;03719 B10176.124"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1014603) 16777216, degreeTerms% "00611 1;00614 \
    -1;02110 -1;02822 -1;03035 -1;03373 -1;03157 -1;03540 -1;03617 -1;03719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00614 B10176.125;02110 B10176.130;02822 B10176.142;03035 B10176.131;03373 B10176.120;03157 B10\
    176.128;03540 B10176.144;03617 B10176.129;03719 B10176.124"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (64953) 67108864, degreeTerms% "02108 1;02109 -1;\
    08629 -1;09873 -1;09992 -1;11012 -1;12396 -1;12659 -1;12704 -1;13428 -1;12781 -1;13499 -1;1356\
    0 -1;13993 -1;12909 -1;13702 -1;13763 -1;14269 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02109 B10176.0;08629 B10176.82;12396 B10176.132;09873 B10176.84;12659 B10176.85;09992 B10176.8\
    6;12704 B10176.101;11012 B10176.88;13428 B10176.89;12781 B10176.9;12909 B10176.10;13499 B10176\
    .11;13702 B10176.12;13560 B10176.13;13763 B10176.14;13993 B10176.15;14269 B10176.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (354999) 67108864, degreeTerms% "02108 1;0211\
    8 -1;05229 -1;09873 -1;07506 -1;11012 -1;06439 -1;12659 -1;08950 -1;13428 -1;08678 -1;1349\
    9 -1;12043 -1;13993 -1;09198 -1;13702 -1;12163 -1;14269 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02118 B10176.0;05229 B10176.91;06439 B10176.92;07506 B10176.93;08950 B10176.94;08678 B10176.3;\
    09198 B10176.4;12043 B10176.7;12163 B10176.8;09873 B10176.84;12659 B10176.85;11012 B10176.88;1\
    3428 B10176.89;13499 B10176.11;13702 B10176.12;13993 B10176.15;14269 B10176.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-225261) 67108864, degreeTerms% "02108 1;02114 -\
    1;05383 -1;09992 -1;07506 -1;11012 -1;06502 -1;12704 -1;08950 -1;13428 -1;08748 -1;13560 -1;12\
    043 -1;13993 -1;09259 -1;13763 -1;12163 -1;14269 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02114 B10176.0;05383 B10176.103;06502 B10176.96;07506 B10176.93;08950 B10176.94;08748 B10\
      176.5;09259 B10176.6;12043 B10176.7;12163 B10176.8;09992 B10176.86;12704 B10176.101;1101\
      2 B10176.88;13428 B10176.89;13560 B10176.13;13763 B10176.14;13993 B10176.15;14269 B10176\
      .16"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-143019) 67108864, degreeTerms% "02108 1;02123 -\
    1;04585 -1;12396 -1;06439 -1;12659 -1;06502 -1;12704 -1;08950 -1;13428 -1;06683 -1;12909 -1;09\
    198 -1;13702 -1;09259 -1;13763 -1;12163 -1;14269 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02123 B10176.0;04585 B10176.137;06439 B10176.92;06502 B10176.96;08950 B10176.94;06683 B10\
      176.2;09198 B10176.4;09259 B10176.6;12163 B10176.8;12396 B10176.132;12659 B10176.85;1270\
      4 B10176.101;13428 B10176.89;12909 B10176.10;13702 B10176.12;13763 B10176.14;14269 B1017\
      6.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-234075) 16777216, degreeTerms% "02108 1;02111 \
    -1;05842 -1;12781 -1;08678 -1;13499 -1;08748 -1;13560 -1;12043 -1;13993 -1;06683 -1;12909 -1;0\
    9198 -1;13702 -1;09259 -1;13763 -1;12163 -1;14269 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02111 B10176.0;05842 B10176.1;06683 B10176.2;08678 B10176.3;09198 B10176.4;08748 B10176.5;0925\
    9 B10176.6;12043 B10176.7;12163 B10176.8;12781 B10176.9;12909 B10176.10;13499 B10176.11;13702 \
    B10176.12;13560 B10176.13;13763 B10176.14;13993 B10176.15;14269 B10176.16"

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
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (24493) 67108864, degreeTerms% "08623 1;0862\
    9 -1;17781 -1;19536 -1;19548 -1;20947 -1;22700 -1;26754 -1;26768 -1;30767 -1;22907 -1;2700\
    0 -1;27011 -1;31009 -1;30441 -1;36797 -1;36815 -1;37919 -1;32039 -1;32175 -1;32190 -1;3313\
    8 -1;38138 -1;38163 -1;38177 -1;38228 -1;38253 -1;38344 -1;38351 -1;38441 -1;38489 -1;3860\
    1 -1;38608 -1;38717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08629 B10176.17;17781 B10176.18;19536 B10176.19;19548 B10176.20;20947 B10176.21;22700 B10176.2\
    2;26754 B10176.23;26768 B10176.24;30767 B10176.25;22907 B10176.26;27000 B10176.27;27011 B10176\
    .109;31009 B10176.29;30441 B10176.30;36797 B10176.31;36815 B10176.32;37919 B10176.33;32039 B10\
    176.34;32175 B10176.35;32190 B10176.36;33138 B10176.37;38138 B10176.97;38163 B10176.98;38177 B\
    10176.99;38228 B10176.41;38253 B10176.42;38344 B10176.43;38351 B10176.44;38441 B10176.45;3848\
    9 B10176.46;38601 B10176.47;38608 B10176.48;38717 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1433) 4194304, degreeTerms% "08623 1;08628 \
    -1;18128 -1;19536 -1;20019 -1;20947 -1;24713 -1;26754 -1;28110 -1;30767 -1;26516 -1;27000 \
    -1;30882 -1;31009 -1;34719 -1;36797 -1;37868 -1;37919 -1;27520 -1;32175 -1;29684 -1;33138 \
    -1;32217 -1;38163 -1;37017 -1;38228 -1;38261 -1;38344 -1;38390 -1;38441 -1;38500 -1;38601 \
    -1;38656 -1;38717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08628 B10176.17;18128 B10176.51;19536 B10176.19;20019 B10176.52;20947 B10176.21;24713 B10176.5\
    3;26754 B10176.23;28110 B10176.54;30767 B10176.25;26516 B10176.55;27000 B10176.27;30882 B10176\
    .56;31009 B10176.29;34719 B10176.57;36797 B10176.31;37868 B10176.58;37919 B10176.33;27520 B101\
    76.59;32175 B10176.35;29684 B10176.104;33138 B10176.37;32217 B10176.61;38163 B10176.98;37017 B\
    10176.62;38228 B10176.41;38261 B10176.63;38344 B10176.43;38390 B10176.64;38441 B10176.45;3850\
    0 B10176.65;38601 B10176.47;38656 B10176.66;38717 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-335441) 67108864, degreeTerms% "08623 1;08\
    627 -1;18153 -1;19548 -1;20019 -1;20947 -1;24749 -1;26768 -1;28110 -1;30767 -1;26538 -1;27\
    011 -1;30882 -1;31009 -1;34734 -1;36815 -1;37868 -1;37919 -1;27550 -1;32190 -1;29684 -1;33\
    138 -1;32228 -1;38177 -1;37017 -1;38228 -1;38273 -1;38351 -1;38390 -1;38441 -1;38518 -1;38\
    608 -1;38656 -1;38717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08627 B10176.17;18153 B10176.105;19548 B10176.20;20019 B10176.52;20947 B10176.21;24749 B10176.\
    68;26768 B10176.24;28110 B10176.54;30767 B10176.25;26538 B10176.76;27011 B10176.109;30882 B101\
    76.56;31009 B10176.29;34734 B10176.70;36815 B10176.32;37868 B10176.58;37919 B10176.33;27550 B1\
    0176.80;32190 B10176.36;29684 B10176.104;33138 B10176.37;32228 B10176.72;38177 B10176.99;3701\
    7 B10176.62;38228 B10176.41;38273 B10176.78;38351 B10176.44;38390 B10176.64;38441 B10176.45;38\
    518 B10176.74;38608 B10176.48;38656 B10176.66;38717 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1533417) 67108864, degreeTerms% "08623 1;0\
    8626 -1;21654 -1;22700 -1;24713 -1;26754 -1;24749 -1;26768 -1;28110 -1;30767 -1;25065 -1;3\
    0441 -1;34719 -1;36797 -1;34734 -1;36815 -1;37868 -1;37919 -1;23531 -1;38138 -1;32217 -1;3\
    8163 -1;32228 -1;38177 -1;37017 -1;38228 -1;32337 -1;38489 -1;38500 -1;38601 -1;38518 -1;3\
    8608 -1;38656 -1;38717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08626 B10176.17;21654 B10176.67;22700 B10176.22;24713 B10176.53;26754 B10176.23;24749 B10176.6\
    8;26768 B10176.24;28110 B10176.54;30767 B10176.25;25065 B10176.69;30441 B10176.30;34719 B10176\
    .57;36797 B10176.31;34734 B10176.70;36815 B10176.32;37868 B10176.58;37919 B10176.33;23531 B101\
    76.71;38138 B10176.97;32217 B10176.61;38163 B10176.98;32228 B10176.72;38177 B10176.99;37017 B1\
    0176.62;38228 B10176.41;32337 B10176.73;38489 B10176.46;38500 B10176.65;38601 B10176.47;38518 \
    B10176.74;38608 B10176.48;38656 B10176.66;38717 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1423355) 67108864, degreeTerms% "08623 1;0\
    8625 -1;21908 -1;22907 -1;26516 -1;27000 -1;26538 -1;27011 -1;30882 -1;31009 -1;25065 -1;3\
    0441 -1;34719 -1;36797 -1;34734 -1;36815 -1;37868 -1;37919 -1;31302 -1;38253 -1;38261 -1;3\
    8344 -1;38273 -1;38351 -1;38390 -1;38441 -1;32337 -1;38489 -1;38500 -1;38601 -1;38518 -1;3\
    8608 -1;38656 -1;38717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08625 B10176.17;21908 B10176.75;22907 B10176.26;26516 B10176.55;27000 B10176.27;26538 B10176.7\
    6;27011 B10176.109;30882 B10176.56;31009 B10176.29;25065 B10176.69;30441 B10176.30;34719 B1017\
    6.57;36797 B10176.31;34734 B10176.70;36815 B10176.32;37868 B10176.58;37919 B10176.33;31302 B10\
    176.77;38253 B10176.42;38261 B10176.63;38344 B10176.43;38273 B10176.78;38351 B10176.44;38390 B\
    10176.64;38441 B10176.45;32337 B10176.73;38489 B10176.46;38500 B10176.65;38601 B10176.47;3851\
    8 B10176.74;38608 B10176.48;38656 B10176.66;38717 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10320


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (363907) 16777216, degreeTerms% "08623 1;0862\
    4 -1;22669 -1;32039 -1;27520 -1;32175 -1;27550 -1;32190 -1;29684 -1;33138 -1;23531 -1;3813\
    8 -1;32217 -1;38163 -1;32228 -1;38177 -1;37017 -1;38228 -1;31302 -1;38253 -1;38261 -1;3834\
    4 -1;38273 -1;38351 -1;38390 -1;38441 -1;32337 -1;38489 -1;38500 -1;38601 -1;38518 -1;3860\
    8 -1;38656 -1;38717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08624 B10176.17;22669 B10176.79;32039 B10176.34;27520 B10176.59;32175 B10176.35;27550 B10176.8\
    0;32190 B10176.36;29684 B10176.104;33138 B10176.37;23531 B10176.71;38138 B10176.97;32217 B1017\
    6.61;38163 B10176.98;32228 B10176.72;38177 B10176.99;37017 B10176.62;38228 B10176.41;31302 B10\
    176.77;38253 B10176.42;38261 B10176.63;38344 B10176.43;38273 B10176.78;38351 B10176.44;38390 B\
    10176.64;38441 B10176.45;32337 B10176.73;38489 B10176.46;38500 B10176.65;38601 B10176.47;3851\
    8 B10176.74;38608 B10176.48;38656 B10176.66;38717 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-206737) 4194304, degreeTerms% "00638 1;0064\
    7 -1;01584 -1;01811 -1;02871 -1;03399 -1;03003 -1;03481 -1;03571 -1;03733 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00647 B10176.116;01584 B10176.117;01811 B10176.138;02871 B10176.142;03399 B10176.120;03003 B10\
    176.143;03481 B10176.139;03571 B10176.144;03733 B10176.124"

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

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-206737) 4194304, degreeTerms% "00638 1;0064\
    7 -1;01584 -1;01811 -1;02871 -1;03399 -1;03003 -1;03481 -1;03571 -1;03733 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3570389) 67108864, degreeTerms% "00638 1;00641 \
    -1;02060 -1;02871 -2;03399 -1;03121 -1;03571 -2;03733 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00641 B10176.125;02060 B10176.130;02871 B10176.142;02871 B10176.145;03399 B10176.120;03121 B10\
    176.128;03571 B10176.144;03571 B10176.146;03733 B10176.124"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4581) 65536, degreeTerms% "00638 1;00639 -1;022\
    63 -1;03003 -2;03481 -1;03121 -1;03571 -2;03733 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00639 B10176.125;02263 B10176.126;03003 B10176.143;03003 B10176.147;03481 B10176.139;03121 B10\
    176.128;03571 B10176.144;03571 B10176.146;03733 B10176.124"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1311729) 67108864, degreeTerms% "02050 1;02051 \
    -1;08635 -1;09880 -2;11019 -1;12379 -1;12651 -2;13421 -1;12754 -1;13466 -2;13973 -1;12882 -1;1\
    3669 -2;14249 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02051 B10176.0;08635 B10176.82;12379 B10176.132;09880 B10176.84;12651 B10176.100;09880 B10176.\
    86;12651 B10176.101;11019 B10176.88;13421 B10176.102;12754 B10176.9;12882 B10176.10;13466 B101\
    76.11;13669 B10176.12;13466 B10176.13;13669 B10176.14;13973 B10176.15;14249 B10176.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-55601) 8388608, degreeTerms% "02050 1;02056 -1;\
    05243 -1;09880 -1;07512 -1;11019 -1;06411 -1;12651 -1;08916 -1;13421 -1;08664 -1;13466 -1;1202\
    6 -1;13973 -1;09185 -1;13669 -1;12144 -1;14249 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02056 B10176.90;05243 B10176.91;06411 B10176.92;07512 B10176.93;08916 B10176.94;08664 B10\
      176.3;09185 B10176.4;12026 B10176.7;12144 B10176.8;09880 B10176.84;12651 B10176.100;1101\
      9 B10176.88;13421 B10176.102;13466 B10176.11;13669 B10176.12;13973 B10176.15;14249 B1017\
      6.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-55601) 8388608, degreeTerms% "02050 1;02056 -1;\
    05243 -1;09880 -1;07512 -1;11019 -1;06411 -1;12651 -1;08916 -1;13421 -1;08664 -1;13466 -1;1202\
    6 -1;13973 -1;09185 -1;13669 -1;12144 -1;14249 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (350267) 67108864, degreeTerms% "02050 1;0206\
    1 -1;04567 -1;12379 -1;06411 -2;12651 -2;08916 -1;13421 -1;06663 -1;12882 -1;09185 -2;1366\
    9 -2;12144 -1;14249 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02061 B10176.0;04567 B10176.137;06411 B10176.92;06411 B10176.96;08916 B10176.94;06663 B10\
      176.2;09185 B10176.4;09185 B10176.6;12144 B10176.8;12379 B10176.132;12651 B10176.100;126\
      51 B10176.101;13421 B10176.102;12882 B10176.10;13669 B10176.12;13669 B10176.14;14249 B10\
      176.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (800077) 67108864, degreeTerms% "02050 1;0205\
    3 -1;05829 -1;12754 -1;08664 -2;13466 -2;12026 -1;13973 -1;06663 -1;12882 -1;09185 -2;1366\
    9 -2;12144 -1;14249 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02053 B10176.0;05829 B10176.1;06663 B10176.2;08664 B10176.3;09185 B10176.4;08664 B10176.5;0918\
    5 B10176.6;12026 B10176.7;12144 B10176.8;12754 B10176.9;12882 B10176.10;13466 B10176.11;13669 \
    B10176.12;13466 B10176.13;13669 B10176.14;13973 B10176.15;14249 B10176.16"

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
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1282103) 67108864, degreeTerms% "08630 1;0\
    8635 -1;17782 -1;19538 -2;20948 -1;22697 -1;26755 -2;30768 -1;22915 -1;27009 -2;31014 -1;3\
    0439 -1;36801 -2;37920 -1;32040 -1;32176 -2;33139 -1;38139 -1;38164 -2;38229 -1;38254 -1;3\
    8345 -2;38442 -1;38490 -1;38602 -2;38718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08635 B10176.17;17782 B10176.18;19538 B10176.19;19538 B10176.20;20948 B10176.21;22697 B10176.2\
    2;26755 B10176.23;26755 B10176.24;30768 B10176.25;22915 B10176.26;27009 B10176.27;27009 B10176\
    .28;31014 B10176.29;30439 B10176.30;36801 B10176.31;36801 B10176.32;37920 B10176.33;32040 B101\
    76.34;32176 B10176.35;32176 B10176.36;33139 B10176.37;38139 B10176.97;38164 B10176.98;38164 B1\
    0176.99;38229 B10176.41;38254 B10176.141;38345 B10176.43;38345 B10176.44;38442 B10176.45;3849\
    0 B10176.46;38602 B10176.47;38602 B10176.48;38718 B10176.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-579741) 33554432, degreeTerms% "08630 1;08\
    634 -1;18132 -1;19538 -1;20020 -1;20948 -1;24716 -1;26755 -1;28111 -1;30768 -1;26531 -1;27\
    009 -1;30888 -1;31014 -1;34718 -1;36801 -1;37869 -1;37920 -1;27524 -1;32176 -1;29685 -1;33\
    139 -1;32211 -1;38164 -1;37018 -1;38229 -1;38257 -1;38345 -1;38391 -1;38442 -1;38496 -1;38\
    602 -1;38657 -1;38718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08634 B10176.50;18132 B10176.51;19538 B10176.19;20020 B10176.52;20948 B10176.21;24716 B10176.5\
    3;26755 B10176.23;28111 B10176.54;30768 B10176.25;26531 B10176.55;27009 B10176.27;30888 B10176\
    .56;31014 B10176.29;34718 B10176.57;36801 B10176.31;37869 B10176.58;37920 B10176.33;27524 B101\
    76.59;32176 B10176.35;29685 B10176.104;33139 B10176.37;32211 B10176.61;38164 B10176.98;37018 B\
    10176.62;38229 B10176.41;38257 B10176.63;38345 B10176.43;38391 B10176.64;38442 B10176.45;3849\
    6 B10176.65;38602 B10176.47;38657 B10176.66;38718 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-579741) 33554432, degreeTerms% "08630 1;08\
    634 -1;18132 -1;19538 -1;20020 -1;20948 -1;24716 -1;26755 -1;28111 -1;30768 -1;26531 -1;27\
    009 -1;30888 -1;31014 -1;34718 -1;36801 -1;37869 -1;37920 -1;27524 -1;32176 -1;29685 -1;33\
    139 -1;32211 -1;38164 -1;37018 -1;38229 -1;38257 -1;38345 -1;38391 -1;38442 -1;38496 -1;38\
    602 -1;38657 -1;38718 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-521805) 67108864, degreeTerms% "08630 1;08633 \
    -1;21650 -1;22697 -1;24716 -2;26755 -2;28111 -1;30768 -1;25063 -1;30439 -1;34718 -2;36801 -2;3\
    7869 -1;37920 -1;23527 -1;38139 -1;32211 -2;38164 -2;37018 -1;38229 -1;32332 -1;38490 -1;3849\
    6 -2;38602 -2;38657 -1;38718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08633 B10176.17;21650 B10176.67;22697 B10176.22;24716 B10176.53;26755 B10176.23;24716 B10176.6\
    8;26755 B10176.24;28111 B10176.54;30768 B10176.25;25063 B10176.69;30439 B10176.30;34718 B10176\
    .57;36801 B10176.31;34718 B10176.70;36801 B10176.32;37869 B10176.58;37920 B10176.33;23527 B101\
    76.71;38139 B10176.97;32211 B10176.61;38164 B10176.98;32211 B10176.72;38164 B10176.99;37018 B1\
    0176.62;38229 B10176.41;32332 B10176.73;38490 B10176.46;38496 B10176.65;38602 B10176.47;38496 \
    B10176.74;38602 B10176.48;38657 B10176.66;38718 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-314759) 67108864, degreeTerms% "08630 1;08632 \
    -1;21924 -1;22915 -1;26531 -2;27009 -2;30888 -1;31014 -1;25063 -1;30439 -1;34718 -2;36801 -2;3\
    7869 -1;37920 -1;31300 -1;38254 -1;38257 -2;38345 -2;38391 -1;38442 -1;32332 -1;38490 -1;3849\
    6 -2;38602 -2;38657 -1;38718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08632 B10176.17;21924 B10176.75;22915 B10176.26;26531 B10176.55;27009 B10176.27;26531 B10176.7\
    6;27009 B10176.28;30888 B10176.56;31014 B10176.29;25063 B10176.69;30439 B10176.30;34718 B10176\
    .57;36801 B10176.31;34718 B10176.70;36801 B10176.32;37869 B10176.58;37920 B10176.33;31300 B101\
    76.77;38254 B10176.141;38257 B10176.63;38345 B10176.43;38257 B10176.78;38345 B10176.44;38391 B\
    10176.64;38442 B10176.45;32332 B10176.73;38490 B10176.46;38496 B10176.65;38602 B10176.47;3849\
    6 B10176.74;38602 B10176.48;38657 B10176.66;38718 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1255035) 16777216, degreeTerms% "08630 1;0\
    8631 -1;22666 -1;32040 -1;27524 -2;32176 -2;29685 -1;33139 -1;23527 -1;38139 -1;32211 -2;3\
    8164 -2;37018 -1;38229 -1;31300 -1;38254 -1;38257 -2;38345 -2;38391 -1;38442 -1;32332 -1;3\
    8490 -1;38496 -2;38602 -2;38657 -1;38718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08631 B10176.17;22666 B10176.79;32040 B10176.34;27524 B10176.59;32176 B10176.35;27524 B10176.8\
    0;32176 B10176.36;29685 B10176.104;33139 B10176.37;23527 B10176.71;38139 B10176.97;32211 B1017\
    6.61;38164 B10176.98;32211 B10176.72;38164 B10176.99;37018 B10176.62;38229 B10176.41;31300 B10\
    176.77;38254 B10176.141;38257 B10176.63;38345 B10176.43;38257 B10176.78;38345 B10176.44;38391 \
    B10176.64;38442 B10176.45;32332 B10176.73;38490 B10176.46;38496 B10176.65;38602 B10176.47;3849\
    6 B10176.74;38602 B10176.48;38657 B10176.66;38718 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10336


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-31037677) 67108864, degreeTerms% "00659 1;0066\
    5 -1;01605 -1;01822 -1;02913 -1;03428 -1;02961 -1;03423 -1;03592 -1;03747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00665 B10176.125;01605 B10176.148;01822 B10176.138;02961 B10176.145;03423 B10176.120;02913 B10\
    176.147;03428 B10176.149;03592 B10176.150;03747 B10176.124"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1950911) 33554432, degreeTerms% "00659 1;00667 -\
    1;01602 -1;01822 -1;02968 -1;03428 -1;02906 -1;03423 -1;03588 -1;03747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00667 B10176.151;01602 B10176.117;01822 B10176.138;02906 B10176.142;03423 B10176.120;02968 B10\
    176.143;03428 B10176.149;03588 B10176.144;03747 B10176.124"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-15969201) 67108864, degreeTerms% "00659 1;0066\
    0 -1;02143 -1;02913 -1;02968 -1;03428 -1;03170 -1;03592 -1;03588 -1;03747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00660 B10176.125;02143 B10176.152;02968 B10176.143;02913 B10176.147;03428 B10176.149;03170 B10\
    176.128;03588 B10176.144;03592 B10176.150;03747 B10176.124"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1290765) 67108864, degreeTerms% "00659 1;00662 \
    -1;02131 -1;02961 -1;02906 -1;03423 -1;03170 -1;03592 -1;03588 -1;03747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00662 B10176.125;02131 B10176.130;02906 B10176.142;02961 B10176.145;03423 B10176.120;03170 B10\
    176.128;03588 B10176.144;03592 B10176.150;03747 B10176.124"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1956129) 33554432, degreeTerms% "02129 1;02130 \
    -1;08642 -1;09887 -1;09957 -1;11030 -1;12402 -1;12666 -1;12697 -1;13438 -1;12786 -1;13513 -1;1\
    3546 -1;14000 -1;12916 -1;13716 -1;13749 -1;14276 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02130 B10176.0;08642 B10176.82;12402 B10176.132;09887 B10176.84;12666 B10176.85;09957 B10176.8\
    6;12697 B10176.101;11030 B10176.88;13438 B10176.89;12786 B10176.9;12916 B10176.10;13513 B10176\
    .11;13716 B10176.12;13546 B10176.13;13749 B10176.14;14000 B10176.15;14276 B10176.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-986415) 67108864, degreeTerms% "02129 1;02139 -\
    1;05257 -1;09887 -1;07518 -1;11030 -1;06453 -1;12666 -1;08964 -1;13438 -1;08699 -1;13513 -1;12\
    050 -1;14000 -1;09211 -1;13716 -1;12175 -1;14276 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02139 B10176.0;05257 B10176.91;06453 B10176.92;07518 B10176.93;08964 B10176.94;08699 B10176.3;\
    09211 B10176.4;12050 B10176.7;12175 B10176.8;09887 B10176.84;12666 B10176.85;11030 B10176.88;1\
    3438 B10176.89;13513 B10176.11;13716 B10176.12;14000 B10176.15;14276 B10176.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3000305) 67108864, degreeTerms% "02129 1;02135 \
    -1;05320 -1;09957 -1;07518 -1;11030 -1;06488 -1;12697 -1;08964 -1;13438 -1;08727 -1;13546 -1;1\
    2050 -1;14000 -1;09238 -1;13749 -1;12175 -1;14276 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02135 B10176.0;05320 B10176.103;06488 B10176.96;07518 B10176.93;08964 B10176.94;08727 B10\
      176.5;09238 B10176.6;12050 B10176.7;12175 B10176.8;09957 B10176.86;12697 B10176.101;1103\
      0 B10176.88;13438 B10176.89;13546 B10176.13;13749 B10176.14;14000 B10176.15;14276 B10176\
      .16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1619379) 67108864, degreeTerms% "02129 1;02144 \
    -1;04591 -1;12402 -1;06453 -1;12666 -1;06488 -1;12697 -1;08964 -1;13438 -1;06690 -1;12916 -1;0\
    9211 -1;13716 -1;09238 -1;13749 -1;12175 -1;14276 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02144 B10176.0;04591 B10176.137;06453 B10176.92;06488 B10176.96;08964 B10176.94;06690 B10\
      176.2;09211 B10176.4;09238 B10176.6;12175 B10176.8;12402 B10176.132;12666 B10176.85;1269\
      7 B10176.101;13438 B10176.89;12916 B10176.10;13716 B10176.12;13749 B10176.14;14276 B1017\
      6.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1688549) 67108864, degreeTerms% "02129 1;02132 \
    -1;05847 -1;12786 -1;08699 -1;13513 -1;08727 -1;13546 -1;12050 -1;14000 -1;06690 -1;12916 -1;0\
    9211 -1;13716 -1;09238 -1;13749 -1;12175 -1;14276 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02132 B10176.0;05847 B10176.1;06690 B10176.2;08699 B10176.3;09211 B10176.4;08727 B10176.5;0923\
    8 B10176.6;12050 B10176.7;12175 B10176.8;12786 B10176.9;12916 B10176.10;13513 B10176.11;13716 \
    B10176.12;13546 B10176.13;13749 B10176.14;14000 B10176.15;14276 B10176.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-454047) 4194304, degreeTerms% "08636 1;0864\
    2 -1;17783 -1;19539 -1;19542 -1;20950 -1;22701 -1;26756 -1;26764 -1;30770 -1;22908 -1;2700\
    7 -1;27004 -1;31011 -1;30442 -1;36803 -1;36807 -1;37921 -1;32041 -1;32177 -1;32183 -1;3314\
    0 -1;38140 -1;38165 -1;38171 -1;38230 -1;38255 -1;38346 -1;38348 -1;38443 -1;38491 -1;3860\
    3 -1;38605 -1;38719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08642 B10176.17;17783 B10176.18;19539 B10176.19;19542 B10176.20;20950 B10176.21;22701 B10176.2\
    2;26756 B10176.23;26764 B10176.24;30770 B10176.25;22908 B10176.153;27007 B10176.27;27004 B1017\
    6.28;31011 B10176.154;30442 B10176.30;36803 B10176.31;36807 B10176.32;37921 B10176.33;32041 B1\
    0176.34;32177 B10176.35;32183 B10176.36;33140 B10176.37;38140 B10176.97;38165 B10176.98;38171 \
    B10176.99;38230 B10176.41;38255 B10176.155;38346 B10176.43;38348 B10176.44;38443 B10176.45;384\
    91 B10176.46;38603 B10176.47;38605 B10176.48;38719 B10176.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1067869) 67108864, degreeTerms% "08636 1;0\
    8641 -1;18133 -1;19539 -1;20021 -1;20950 -1;24719 -1;26756 -1;28113 -1;30770 -1;26529 -1;2\
    7007 -1;30885 -1;31011 -1;34721 -1;36803 -1;37870 -1;37921 -1;27525 -1;32177 -1;29687 -1;3\
    3140 -1;32219 -1;38165 -1;37020 -1;38230 -1;38265 -1;38346 -1;38392 -1;38443 -1;38504 -1;3\
    8603 -1;38658 -1;38719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08641 B10176.17;18133 B10176.51;19539 B10176.19;20021 B10176.52;20950 B10176.21;24719 B10176.5\
    3;26756 B10176.23;28113 B10176.54;30770 B10176.25;26529 B10176.55;27007 B10176.27;30885 B10176\
    .156;31011 B10176.154;34721 B10176.57;36803 B10176.31;37870 B10176.58;37921 B10176.33;27525 B1\
    0176.59;32177 B10176.35;29687 B10176.104;33140 B10176.37;32219 B10176.61;38165 B10176.98;3702\
    0 B10176.62;38230 B10176.41;38265 B10176.63;38346 B10176.43;38392 B10176.64;38443 B10176.45;38\
    504 B10176.65;38603 B10176.47;38658 B10176.66;38719 B10176.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1104135) 67108864, degreeTerms% "08636 1;0\
    8640 -1;18138 -1;19542 -1;20021 -1;20950 -1;24731 -1;26764 -1;28113 -1;30770 -1;26520 -1;2\
    7004 -1;30885 -1;31011 -1;34731 -1;36807 -1;37870 -1;37921 -1;27531 -1;32183 -1;29687 -1;3\
    3140 -1;32226 -1;38171 -1;37020 -1;38230 -1;38270 -1;38348 -1;38392 -1;38443 -1;38515 -1;3\
    8605 -1;38658 -1;38719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08640 B10176.17;18138 B10176.105;19542 B10176.20;20021 B10176.52;20950 B10176.21;24731 B10176.\
    68;26764 B10176.24;28113 B10176.54;30770 B10176.25;26520 B10176.76;27004 B10176.28;30885 B1017\
    6.156;31011 B10176.154;34731 B10176.70;36807 B10176.32;37870 B10176.58;37921 B10176.33;27531 B\
    10176.80;32183 B10176.36;29687 B10176.104;33140 B10176.37;32226 B10176.72;38171 B10176.99;3702\
    0 B10176.62;38230 B10176.41;38270 B10176.78;38348 B10176.44;38392 B10176.64;38443 B10176.45;38\
    515 B10176.74;38605 B10176.48;38658 B10176.66;38719 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (150973) 16777216, degreeTerms% "08636 1;08639 -\
    1;21655 -1;22701 -1;24719 -1;26756 -1;24731 -1;26764 -1;28113 -1;30770 -1;25066 -1;30442 -1;34\
    721 -1;36803 -1;34731 -1;36807 -1;37870 -1;37921 -1;23532 -1;38140 -1;32219 -1;38165 -1;32226 \
    -1;38171 -1;37020 -1;38230 -1;32338 -1;38491 -1;38504 -1;38603 -1;38515 -1;38605 -1;38658 -1;3\
    8719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08639 B10176.17;21655 B10176.67;22701 B10176.22;24719 B10176.53;26756 B10176.23;24731 B10176.6\
    8;26764 B10176.24;28113 B10176.54;30770 B10176.25;25066 B10176.69;30442 B10176.30;34721 B10176\
    .57;36803 B10176.31;34731 B10176.70;36807 B10176.32;37870 B10176.58;37921 B10176.33;23532 B101\
    76.71;38140 B10176.97;32219 B10176.61;38165 B10176.98;32226 B10176.72;38171 B10176.99;37020 B1\
    0176.62;38230 B10176.41;32338 B10176.73;38491 B10176.46;38504 B10176.65;38603 B10176.47;38515 \
    B10176.74;38605 B10176.48;38658 B10176.66;38719 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-10614021) 67108864, degreeTerms% "08636 1;\
    08638 -1;21909 -1;22908 -1;26529 -1;27007 -1;26520 -1;27004 -1;30885 -1;31011 -1;25066 -1;\
    30442 -1;34721 -1;36803 -1;34731 -1;36807 -1;37870 -1;37921 -1;31303 -1;38255 -1;38265 -1;\
    38346 -1;38270 -1;38348 -1;38392 -1;38443 -1;32338 -1;38491 -1;38504 -1;38603 -1;38515 -1;\
    38605 -1;38658 -1;38719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08638 B10176.17;21909 B10176.157;22908 B10176.153;26529 B10176.55;27007 B10176.27;26520 B10176\
    .76;27004 B10176.28;30885 B10176.156;31011 B10176.154;25066 B10176.69;30442 B10176.30;34721 B1\
    0176.57;36803 B10176.31;34731 B10176.70;36807 B10176.32;37870 B10176.58;37921 B10176.33;31303 \
    B10176.77;38255 B10176.155;38265 B10176.63;38346 B10176.43;38270 B10176.78;38348 B10176.44;383\
    92 B10176.64;38443 B10176.45;32338 B10176.73;38491 B10176.46;38504 B10176.65;38603 B10176.47;3\
    8515 B10176.74;38605 B10176.48;38658 B10176.66;38719 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1729775) 16777216, degreeTerms% "08636 1;0\
    8637 -1;22670 -1;32041 -1;27525 -1;32177 -1;27531 -1;32183 -1;29687 -1;33140 -1;23532 -1;3\
    8140 -1;32219 -1;38165 -1;32226 -1;38171 -1;37020 -1;38230 -1;31303 -1;38255 -1;38265 -1;3\
    8346 -1;38270 -1;38348 -1;38392 -1;38443 -1;32338 -1;38491 -1;38504 -1;38603 -1;38515 -1;3\
    8605 -1;38658 -1;38719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08637 B10176.17;22670 B10176.79;32041 B10176.34;27525 B10176.59;32177 B10176.35;27531 B10176.8\
    0;32183 B10176.36;29687 B10176.104;33140 B10176.37;23532 B10176.71;38140 B10176.97;32219 B1017\
    6.61;38165 B10176.98;32226 B10176.72;38171 B10176.99;37020 B10176.62;38230 B10176.41;31303 B10\
    176.77;38255 B10176.155;38265 B10176.63;38346 B10176.43;38270 B10176.78;38348 B10176.44;38392 \
    B10176.64;38443 B10176.45;32338 B10176.73;38491 B10176.46;38504 B10176.65;38603 B10176.47;3851\
    5 B10176.74;38605 B10176.48;38658 B10176.66;38719 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-64329) 33554432, degreeTerms% "00576 1;00596 -\
    1;01523 -1;01776 -1;02934 -1;03467 -1;02788 -1;03336 -1;03524 -1;03703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00596 B10176.125;01523 B10176.117;01776 B10176.118;02788 B10176.142;03336 B10176.120;02934 B10\
    176.143;03467 B10176.122;03524 B10176.144;03703 B10176.124"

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

end EN.Certificate.ReplayDegreeRows.Rows10336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10352


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2060803) 67108864, degreeTerms% "00576 1;00586 \
    -1;01660 -1;01776 -1;03061 -1;03467 -1;03022 -1;03336 -1;03604 -1;03703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00586 B10176.125;01660 B10176.140;01776 B10176.118;03022 B10176.131;03336 B10176.120;03061 B10\
    176.127;03467 B10176.122;03604 B10176.129;03703 B10176.124"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-804511) 8388608, degreeTerms% "00576 1;0057\
    7 -1;02254 -1;02934 -1;03061 -1;03467 -1;03099 -1;03524 -1;03604 -1;03703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00577 B10176.125;02254 B10176.126;02934 B10176.143;03061 B10176.127;03467 B10176.122;03099 B10\
    176.128;03524 B10176.144;03604 B10176.129;03703 B10176.124"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3561735) 67108864, degreeTerms% "00576 1;00580 \
    -1;02031 -1;02788 -1;03022 -1;03336 -1;03099 -1;03524 -1;03604 -1;03703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00580 B10176.125;02031 B10176.130;02788 B10176.142;03022 B10176.131;03336 B10176.120;03099 B10\
    176.128;03524 B10176.144;03604 B10176.129;03703 B10176.124"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-330457) 33554432, degreeTerms% "02240 1;02241 -\
    1;08649 -1;09950 -1;10013 -1;11050 -1;12435 -1;12712 -1;12737 -1;13445 -1;12751 -1;13600 -1;13\
    619 -1;14039 -1;13005 -1;13803 -1;13822 -1;14315 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02241 B10176.0;08649 B10176.82;12435 B10176.132;09950 B10176.84;12712 B10176.85;10013 B10176.8\
    6;12737 B10176.87;11050 B10176.88;13445 B10176.89;12751 B10176.106;13005 B10176.10;13600 B1017\
    6.11;13803 B10176.12;13619 B10176.13;13822 B10176.14;14039 B10176.15;14315 B10176.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (127121) 67108864, degreeTerms% "02240 1;0225\
    0 -1;05306 -1;09950 -1;07531 -1;11050 -1;06614 -1;12712 -1;09076 -1;13445 -1;08804 -1;1360\
    0 -1;12102 -1;14039 -1;09299 -1;13803 -1;12224 -1;14315 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02250 B10176.0;05306 B10176.91;06614 B10176.92;07531 B10176.93;09076 B10176.94;08804 B10176.3;\
    09299 B10176.4;12102 B10176.7;12224 B10176.8;09950 B10176.84;12712 B10176.85;11050 B10176.88;1\
    3445 B10176.89;13600 B10176.11;13803 B10176.12;14039 B10176.15;14315 B10176.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-487799) 33554432, degreeTerms% "02240 1;02246 -\
    1;05404 -1;10013 -1;07531 -1;11050 -1;06649 -1;12737 -1;09076 -1;13445 -1;08888 -1;13619 -1;12\
    102 -1;14039 -1;09346 -1;13822 -1;12224 -1;14315 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02246 B10176.0;05404 B10176.103;06649 B10176.96;07531 B10176.93;09076 B10176.94;08888 B10\
      176.5;09346 B10176.6;12102 B10176.7;12224 B10176.8;10013 B10176.86;12737 B10176.87;1105\
      0 B10176.88;13445 B10176.89;13619 B10176.13;13822 B10176.14;14039 B10176.15;14315 B10176\
      .16"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2027877) 67108864, degreeTerms% "02240 1;02255 \
    -1;04632 -1;12435 -1;06614 -1;12712 -1;06649 -1;12737 -1;09076 -1;13445 -1;06767 -1;13005 -1;0\
    9299 -1;13803 -1;09346 -1;13822 -1;12224 -1;14315 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02255 B10176.0;04632 B10176.137;06614 B10176.92;06649 B10176.96;09076 B10176.94;06767 B10\
      176.2;09299 B10176.4;09346 B10176.6;12224 B10176.8;12435 B10176.132;12712 B10176.85;1273\
      7 B10176.87;13445 B10176.89;13005 B10176.10;13803 B10176.12;13822 B10176.14;14315 B10176\
      .16"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (929777) 67108864, degreeTerms% "02240 1;0224\
    3 -1;05823 -1;12751 -1;08804 -1;13600 -1;08888 -1;13619 -1;12102 -1;14039 -1;06767 -1;1300\
    5 -1;09299 -1;13803 -1;09346 -1;13822 -1;12224 -1;14315 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02243 B10176.0;05823 B10176.107;06767 B10176.2;08804 B10176.3;09299 B10176.4;08888 B10176.5;09\
    346 B10176.6;12102 B10176.7;12224 B10176.8;12751 B10176.106;13005 B10176.10;13600 B10176.11;13\
    803 B10176.12;13619 B10176.13;13822 B10176.14;14039 B10176.15;14315 B10176.16"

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
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1854481) 67108864, degreeTerms% "08643 1;08\
    649 -1;17784 -1;19540 -1;19549 -1;20951 -1;22707 -1;26763 -1;26770 -1;30772 -1;22903 -1;26\
    998 -1;27010 -1;31008 -1;30449 -1;36804 -1;36816 -1;37922 -1;32045 -1;32182 -1;32195 -1;33\
    145 -1;38143 -1;38170 -1;38180 -1;38231 -1;38252 -1;38347 -1;38352 -1;38444 -1;38492 -1;38\
    604 -1;38609 -1;38720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08649 B10176.17;17784 B10176.18;19540 B10176.19;19549 B10176.20;20951 B10176.21;22707 B10176.2\
    2;26763 B10176.23;26770 B10176.24;30772 B10176.25;22903 B10176.26;26998 B10176.27;27010 B10176\
    .109;31008 B10176.29;30449 B10176.30;36804 B10176.31;36816 B10176.32;37922 B10176.33;32045 B10\
    176.34;32182 B10176.35;32195 B10176.36;33145 B10176.37;38143 B10176.97;38170 B10176.98;38180 B\
    10176.99;38231 B10176.41;38252 B10176.42;38347 B10176.43;38352 B10176.44;38444 B10176.45;3849\
    2 B10176.46;38604 B10176.47;38609 B10176.48;38720 B10176.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (3049507) 67108864, degreeTerms% "08643 1;08648 -\
    1;18134 -1;19540 -1;20024 -1;20951 -1;24728 -1;26763 -1;28124 -1;30772 -1;26514 -1;26998 -1;30\
    880 -1;31008 -1;34737 -1;36804 -1;37871 -1;37922 -1;27527 -1;32182 -1;29691 -1;33145 -1;32259 \
    -1;38170 -1;37025 -1;38231 -1;38283 -1;38347 -1;38393 -1;38444 -1;38528 -1;38604 -1;38659 -1;3\
    8720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08648 B10176.17;18134 B10176.51;19540 B10176.19;20024 B10176.52;20951 B10176.21;24728 B10176.5\
    3;26763 B10176.23;28124 B10176.54;30772 B10176.25;26514 B10176.55;26998 B10176.27;30880 B10176\
    .56;31008 B10176.29;34737 B10176.57;36804 B10176.31;37871 B10176.58;37922 B10176.33;27527 B101\
    76.59;32182 B10176.35;29691 B10176.60;33145 B10176.37;32259 B10176.61;38170 B10176.98;37025 B1\
    0176.62;38231 B10176.41;38283 B10176.63;38347 B10176.43;38393 B10176.64;38444 B10176.45;38528 \
    B10176.65;38604 B10176.47;38659 B10176.66;38720 B10176.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (124809) 67108864, degreeTerms% "08643 1;08647 -\
    1;18154 -1;19549 -1;20024 -1;20951 -1;24755 -1;26770 -1;28124 -1;30772 -1;26536 -1;27010 -1;30\
    880 -1;31008 -1;34746 -1;36816 -1;37871 -1;37922 -1;27552 -1;32195 -1;29691 -1;33145 -1;32264 \
    -1;38180 -1;37025 -1;38231 -1;38286 -1;38352 -1;38393 -1;38444 -1;38531 -1;38609 -1;38659 -1;3\
    8720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08647 B10176.17;18154 B10176.105;19549 B10176.20;20024 B10176.52;20951 B10176.21;24755 B10176.\
    68;26770 B10176.24;28124 B10176.54;30772 B10176.25;26536 B10176.76;27010 B10176.109;30880 B101\
    76.56;31008 B10176.29;34746 B10176.70;36816 B10176.32;37871 B10176.58;37922 B10176.33;27552 B1\
    0176.80;32195 B10176.36;29691 B10176.60;33145 B10176.37;32264 B10176.72;38180 B10176.99;37025 \
    B10176.62;38231 B10176.41;38286 B10176.113;38352 B10176.44;38393 B10176.64;38444 B10176.45;385\
    31 B10176.112;38609 B10176.48;38659 B10176.66;38720 B10176.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4991699) 67108864, degreeTerms% "08643 1;0\
    8646 -1;21665 -1;22707 -1;24728 -1;26763 -1;24755 -1;26770 -1;28124 -1;30772 -1;25075 -1;3\
    0449 -1;34737 -1;36804 -1;34746 -1;36816 -1;37871 -1;37922 -1;23545 -1;38143 -1;32259 -1;3\
    8170 -1;32264 -1;38180 -1;37025 -1;38231 -1;32363 -1;38492 -1;38528 -1;38604 -1;38531 -1;3\
    8609 -1;38659 -1;38720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08646 B10176.17;21665 B10176.67;22707 B10176.22;24728 B10176.53;26763 B10176.23;24755 B10176.6\
    8;26770 B10176.24;28124 B10176.54;30772 B10176.25;25075 B10176.69;30449 B10176.30;34737 B10176\
    .57;36804 B10176.31;34746 B10176.70;36816 B10176.32;37871 B10176.58;37922 B10176.33;23545 B101\
    76.71;38143 B10176.97;32259 B10176.61;38170 B10176.98;32264 B10176.72;38180 B10176.99;37025 B1\
    0176.62;38231 B10176.41;32363 B10176.73;38492 B10176.46;38528 B10176.65;38604 B10176.47;38531 \
    B10176.112;38609 B10176.48;38659 B10176.66;38720 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3771795) 67108864, degreeTerms% "08643 1;0\
    8645 -1;21903 -1;22903 -1;26514 -1;26998 -1;26536 -1;27010 -1;30880 -1;31008 -1;25075 -1;3\
    0449 -1;34737 -1;36804 -1;34746 -1;36816 -1;37871 -1;37922 -1;31299 -1;38252 -1;38283 -1;3\
    8347 -1;38286 -1;38352 -1;38393 -1;38444 -1;32363 -1;38492 -1;38528 -1;38604 -1;38531 -1;3\
    8609 -1;38659 -1;38720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08645 B10176.17;21903 B10176.75;22903 B10176.26;26514 B10176.55;26998 B10176.27;26536 B10176.7\
    6;27010 B10176.109;30880 B10176.56;31008 B10176.29;25075 B10176.69;30449 B10176.30;34737 B1017\
    6.57;36804 B10176.31;34746 B10176.70;36816 B10176.32;37871 B10176.58;37922 B10176.33;31299 B10\
    176.81;38252 B10176.42;38283 B10176.63;38347 B10176.43;38286 B10176.113;38352 B10176.44;38393 \
    B10176.64;38444 B10176.45;32363 B10176.73;38492 B10176.46;38528 B10176.65;38604 B10176.47;3853\
    1 B10176.112;38609 B10176.48;38659 B10176.66;38720 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-107581) 2097152, degreeTerms% "08643 1;08644 -\
    1;22676 -1;32045 -1;27527 -1;32182 -1;27552 -1;32195 -1;29691 -1;33145 -1;23545 -1;38143 -1;32\
    259 -1;38170 -1;32264 -1;38180 -1;37025 -1;38231 -1;31299 -1;38252 -1;38283 -1;38347 -1;38286 \
    -1;38352 -1;38393 -1;38444 -1;32363 -1;38492 -1;38528 -1;38604 -1;38531 -1;38609 -1;38659 -1;3\
    8720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08644 B10176.17;22676 B10176.79;32045 B10176.34;27527 B10176.59;32182 B10176.35;27552 B10176.8\
    0;32195 B10176.36;29691 B10176.60;33145 B10176.37;23545 B10176.71;38143 B10176.97;32259 B10176\
    .61;38170 B10176.98;32264 B10176.72;38180 B10176.99;37025 B10176.62;38231 B10176.41;31299 B101\
    76.81;38252 B10176.42;38283 B10176.63;38347 B10176.43;38286 B10176.113;38352 B10176.44;38393 B\
    10176.64;38444 B10176.45;32363 B10176.73;38492 B10176.46;38528 B10176.65;38604 B10176.47;3853\
    1 B10176.112;38609 B10176.48;38659 B10176.66;38720 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00635 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-989543) 67108864, degreeTerms% "00635 1;00645 \
    -1;01581 -1;01808 -1;03010 -1;03483 -1;02864 -1;03394 -1;03567 -1;03731 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00645 B10176.116;01581 B10176.117;01808 B10176.118;02864 B10176.142;03394 B10176.120;03010 B10\
    176.143;03483 B10176.122;03567 B10176.144;03731 B10176.124"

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

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-989543) 67108864, degreeTerms% "00635 1;00645 \
    -1;01581 -1;01808 -1;03010 -1;03483 -1;02864 -1;03394 -1;03567 -1;03731 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows10352
end
end
end

/- ENReplay.Batches.Degree.B0162 -/
section
/- ENReplay.Batches.Degree.B0162 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10368


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00635 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3072649) 33554432, degreeTerms% "00635 1;00636 \
    -1;02271 -1;03010 -2;03483 -1;03117 -1;03567 -2;03731 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00636 B10368.0;02271 B10368.1;03010 B10368.2;03010 B10368.3;03483 B10368.4;03117 B10368.5;0356\
    7 B10368.6;03567 B10368.7;03731 B10368.8"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00635 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-7304063) 67108864, degreeTerms% "00635 1;00639 \
    -1;02052 -1;02864 -2;03394 -1;03117 -1;03567 -2;03731 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00639 B10368.0;02052 B10368.9;02864 B10368.10;02864 B10368.11;03394 B10368.12;03117 B10368.5;0\
    3567 B10368.6;03567 B10368.7;03731 B10368.8"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02261 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-6520831) 67108864, degreeTerms% "02261 1;02262 \
    -1;08655 -1;09964 -2;11056 -1;12441 -1;12719 -2;13451 -1;12757 -1;13612 -2;14046 -1;13012 -1;1\
    3815 -2;14322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02262 B10368.13;08655 B10368.14;12441 B10368.15;09964 B10368.16;12719 B10368.17;09964 B10368.1\
    8;12719 B10368.19;11056 B10368.20;13451 B10368.21;12757 B10368.22;13012 B10368.23;13612 B10368\
    .24;13815 B10368.25;13612 B10368.26;13815 B10368.27;14046 B10368.28;14322 B10368.29"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02261 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-725569) 33554432, degreeTerms% "02261 1;02267 -\
    1;05334 -1;09964 -1;07544 -1;11056 -1;06628 -1;12719 -1;09083 -1;13451 -1;08825 -1;13612 -1;12\
    115 -1;14046 -1;09312 -1;13815 -1;12230 -1;14322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02267 B10368.30;05334 B10368.31;06628 B10368.32;07544 B10368.33;09083 B10368.34;08825 B10368.3\
    5;09312 B10368.36;12115 B10368.37;12230 B10368.38;09964 B10368.16;12719 B10368.17;11056 B10368\
    .20;13451 B10368.21;13612 B10368.24;13815 B10368.25;14046 B10368.28;14322 B10368.29"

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
noncomputable def row4 : WeightedRow := ⟨mkRat (-725569) 33554432, degreeTerms% "02261 1;02267 -\
    1;05334 -1;09964 -1;07544 -1;11056 -1;06628 -1;12719 -1;09083 -1;13451 -1;08825 -1;13612 -1;12\
    115 -1;14046 -1;09312 -1;13815 -1;12230 -1;14322 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02261 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (307125) 33554432, degreeTerms% "02261 1;0227\
    2 -1;04638 -1;12441 -1;06628 -2;12719 -2;09083 -1;13451 -1;06774 -1;13012 -1;09312 -2;1381\
    5 -2;12230 -1;14322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02272 B10368.13;04638 B10368.39;06628 B10368.32;06628 B10368.40;09083 B10368.34;06774 B10368.4\
    1;09312 B10368.36;09312 B10368.42;12230 B10368.38;12441 B10368.15;12719 B10368.17;12719 B10368\
    .19;13451 B10368.21;13012 B10368.23;13815 B10368.25;13815 B10368.27;14322 B10368.29"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02261 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (120153) 33554432, degreeTerms% "02261 1;0226\
    4 -1;05830 -1;12757 -1;08825 -2;13612 -2;12115 -1;14046 -1;06774 -1;13012 -1;09312 -2;1381\
    5 -2;12230 -1;14322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02264 B10368.13;05830 B10368.43;06774 B10368.41;08825 B10368.35;09312 B10368.36;08825 B10368.4\
    4;09312 B10368.42;12115 B10368.37;12230 B10368.38;12757 B10368.22;13012 B10368.23;13612 B10368\
    .24;13815 B10368.25;13612 B10368.26;13815 B10368.27;14046 B10368.28;14322 B10368.29"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08650 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3828947) 33554432, degreeTerms% "08650 1;08655 \
    -1;17785 -1;19543 -2;20952 -1;22708 -1;26765 -2;30773 -1;22904 -1;27002 -2;31010 -1;30450 -1;3\
    6809 -2;37923 -1;32046 -1;32184 -2;33146 -1;38144 -1;38172 -2;38232 -1;38254 -1;38349 -2;3844\
    5 -1;38493 -1;38606 -2;38721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08655 B10368.45;17785 B10368.46;19543 B10368.47;19543 B10368.48;20952 B10368.49;22708 B10368.5\
    0;26765 B10368.51;26765 B10368.52;30773 B10368.53;22904 B10368.54;27002 B10368.55;27002 B10368\
    .56;31010 B10368.57;30450 B10368.58;36809 B10368.59;36809 B10368.60;37923 B10368.61;32046 B103\
    68.62;32184 B10368.63;32184 B10368.64;33146 B10368.65;38144 B10368.66;38172 B10368.67;38172 B1\
    0368.68;38232 B10368.69;38254 B10368.70;38349 B10368.71;38349 B10368.72;38445 B10368.73;38493 \
    B10368.74;38606 B10368.75;38606 B10368.76;38721 B10368.77"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08650 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (21395) 16777216, degreeTerms% "08650 1;0865\
    4 -1;18139 -1;19543 -1;20026 -1;20952 -1;24734 -1;26765 -1;28125 -1;30773 -1;26518 -1;2700\
    2 -1;30883 -1;31010 -1;34739 -1;36809 -1;37872 -1;37923 -1;27532 -1;32184 -1;29692 -1;3314\
    6 -1;32261 -1;38172 -1;37026 -1;38232 -1;38285 -1;38349 -1;38394 -1;38445 -1;38530 -1;3860\
    6 -1;38660 -1;38721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08654 B10368.78;18139 B10368.79;19543 B10368.47;20026 B10368.80;20952 B10368.49;24734 B10368.8\
    1;26765 B10368.51;28125 B10368.82;30773 B10368.53;26518 B10368.83;27002 B10368.55;30883 B10368\
    .84;31010 B10368.57;34739 B10368.85;36809 B10368.59;37872 B10368.86;37923 B10368.61;27532 B103\
    68.87;32184 B10368.63;29692 B10368.88;33146 B10368.65;32261 B10368.89;38172 B10368.67;37026 B1\
    0368.90;38232 B10368.69;38285 B10368.91;38349 B10368.71;38394 B10368.92;38445 B10368.73;38530 \
    B10368.93;38606 B10368.75;38660 B10368.94;38721 B10368.77"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (21395) 16777216, degreeTerms% "08650 1;0865\
    4 -1;18139 -1;19543 -1;20026 -1;20952 -1;24734 -1;26765 -1;28125 -1;30773 -1;26518 -1;2700\
    2 -1;30883 -1;31010 -1;34739 -1;36809 -1;37872 -1;37923 -1;27532 -1;32184 -1;29692 -1;3314\
    6 -1;32261 -1;38172 -1;37026 -1;38232 -1;38285 -1;38349 -1;38394 -1;38445 -1;38530 -1;3860\
    6 -1;38660 -1;38721 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08650 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2311553) 33554432, degreeTerms% "08650 1;0\
    8653 -1;21666 -1;22708 -1;24734 -2;26765 -2;28125 -1;30773 -1;25076 -1;30450 -1;34739 -2;3\
    6809 -2;37872 -1;37923 -1;23546 -1;38144 -1;32261 -2;38172 -2;37026 -1;38232 -1;32364 -1;3\
    8493 -1;38530 -2;38606 -2;38660 -1;38721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08653 B10368.45;21666 B10368.95;22708 B10368.50;24734 B10368.81;26765 B10368.51;24734 B10368.9\
    6;26765 B10368.52;28125 B10368.82;30773 B10368.53;25076 B10368.97;30450 B10368.58;34739 B10368\
    .85;36809 B10368.59;34739 B10368.98;36809 B10368.60;37872 B10368.86;37923 B10368.61;23546 B103\
    68.99;38144 B10368.66;32261 B10368.89;38172 B10368.67;32261 B10368.100;38172 B10368.68;37026 B\
    10368.90;38232 B10368.69;32364 B10368.101;38493 B10368.74;38530 B10368.93;38606 B10368.75;3853\
    0 B10368.102;38606 B10368.76;38660 B10368.94;38721 B10368.77"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08650 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-6043247) 67108864, degreeTerms% "08650 1;0\
    8652 -1;21904 -1;22904 -1;26518 -2;27002 -2;30883 -1;31010 -1;25076 -1;30450 -1;34739 -2;3\
    6809 -2;37872 -1;37923 -1;31300 -1;38254 -1;38285 -2;38349 -2;38394 -1;38445 -1;32364 -1;3\
    8493 -1;38530 -2;38606 -2;38660 -1;38721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08652 B10368.45;21904 B10368.103;22904 B10368.54;26518 B10368.83;27002 B10368.55;26518 B10368.\
    104;27002 B10368.56;30883 B10368.84;31010 B10368.57;25076 B10368.97;30450 B10368.58;34739 B103\
    68.85;36809 B10368.59;34739 B10368.98;36809 B10368.60;37872 B10368.86;37923 B10368.61;31300 B1\
    0368.105;38254 B10368.70;38285 B10368.91;38349 B10368.71;38285 B10368.106;38349 B10368.72;3839\
    4 B10368.92;38445 B10368.73;32364 B10368.101;38493 B10368.74;38530 B10368.93;38606 B10368.75;3\
    8530 B10368.102;38606 B10368.76;38660 B10368.94;38721 B10368.77"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08650 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-131511) 16777216, degreeTerms% "08650 1;08651 \
    -1;22677 -1;32046 -1;27532 -2;32184 -2;29692 -1;33146 -1;23546 -1;38144 -1;32261 -2;38172 -2;3\
    7026 -1;38232 -1;31300 -1;38254 -1;38285 -2;38349 -2;38394 -1;38445 -1;32364 -1;38493 -1;3853\
    0 -2;38606 -2;38660 -1;38721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08651 B10368.45;22677 B10368.107;32046 B10368.62;27532 B10368.87;32184 B10368.63;27532 B10368.\
    108;32184 B10368.64;29692 B10368.88;33146 B10368.65;23546 B10368.99;38144 B10368.66;32261 B103\
    68.89;38172 B10368.67;32261 B10368.100;38172 B10368.68;37026 B10368.90;38232 B10368.69;31300 B\
    10368.105;38254 B10368.70;38285 B10368.91;38349 B10368.71;38285 B10368.106;38349 B10368.72;383\
    94 B10368.92;38445 B10368.73;32364 B10368.101;38493 B10368.74;38530 B10368.93;38606 B10368.75;\
    38530 B10368.102;38606 B10368.76;38660 B10368.94;38721 B10368.77"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02927 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-453037) 67108864, degreeTerms% "02927 1;02929 \
    -1;08662 -1;10056 -1;10625 -1;11304 -1;12674 -1;13236 -1;13724 -1;14173 -1;13464 -1;14603 -1;1\
    4723 -1;14958 -1;14827 -1;15017 -1;15199 -1;15361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02929 B10368.109;08662 B10368.110;10056 B10368.111;10625 B10368.112;11304 B10368.113;12674 B10\
    368.114;13236 B10368.115;13724 B10368.116;14173 B10368.117;13464 B10368.118;14603 B10368.119;1\
    4723 B10368.120;14958 B10368.121;14827 B10368.122;15017 B10368.123;15199 B10368.124;15361 B103\
    68.125"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02927 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-149059) 8388608, degreeTerms% "02927 1;02941 -\
    1;05743 -1;10056 -1;07951 -1;11304 -1;07983 -1;13236 -1;10827 -1;14173 -1;10140 -1;14603 -1;13\
    289 -1;14958 -1;11396 -1;15017 -1;14210 -1;15361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02941 B10368.109;05743 B10368.126;07951 B10368.127;07983 B10368.128;10827 B10368.129;10056 B10\
    368.111;11304 B10368.113;13236 B10368.115;14173 B10368.117;10140 B10368.130;13289 B10368.131;1\
    1396 B10368.132;14210 B10368.133;14603 B10368.119;14958 B10368.121;15017 B10368.123;15361 B103\
    68.125"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02927 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-791883) 67108864, degreeTerms% "02927 1;02936 \
    -1;06616 -1;10625 -1;07951 -1;11304 -1;10249 -1;13724 -1;10827 -1;14173 -1;12711 -1;14723 -1;1\
    3289 -1;14958 -1;13770 -1;15199 -1;14210 -1;15361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02936 B10368.109;06616 B10368.134;07951 B10368.127;10249 B10368.135;10827 B10368.129;10625 B10\
    368.112;11304 B10368.113;13724 B10368.116;14173 B10368.117;12711 B10368.136;13289 B10368.131;1\
    3770 B10368.137;14210 B10368.133;14723 B10368.120;14958 B10368.121;15199 B10368.124;15361 B103\
    68.125"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10384


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02927 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-505543) 67108864, degreeTerms% "02927 1;02932 -\
    1;06636 -1;12674 -1;07983 -1;13236 -1;10249 -1;13724 -1;10827 -1;14173 -1;10685 -1;14827 -1;11\
    396 -1;15017 -1;13770 -1;15199 -1;14210 -1;15361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02932 B10368.109;06636 B10368.138;07983 B10368.128;10249 B10368.135;10827 B10368.129;12674 B10\
    368.114;13236 B10368.115;13724 B10368.116;14173 B10368.117;10685 B10368.139;11396 B10368.132;1\
    3770 B10368.137;14210 B10368.133;14827 B10368.122;15017 B10368.123;15199 B10368.124;15361 B103\
    68.125"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02927 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-17623) 1048576, degreeTerms% "02927 1;02928 -1;\
    08868 -1;13464 -1;10140 -1;14603 -1;12711 -1;14723 -1;13289 -1;14958 -1;10685 -1;14827 -1;1139\
    6 -1;15017 -1;13770 -1;15199 -1;14210 -1;15361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02928 B10368.109;08868 B10368.140;10140 B10368.130;12711 B10368.136;13289 B10368.131;10685 B10\
    368.139;11396 B10368.132;13770 B10368.137;14210 B10368.133;13464 B10368.118;14603 B10368.119;1\
    4723 B10368.120;14958 B10368.121;14827 B10368.122;15017 B10368.123;15199 B10368.124;15361 B103\
    68.125"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-341231) 33554432, degreeTerms% "08656 1;08662 -\
    1;17786 -1;19550 -1;19605 -1;20953 -1;22764 -1;26773 -1;26839 -1;30776 -1;22955 -1;27014 -1;27\
    052 -1;31017 -1;30530 -1;36817 -1;36863 -1;37924 -1;32091 -1;32276 -1;32680 -1;33239 -1;38157 \
    -1;38191 -1;38729 -1;38766 -1;38298 -1;38839 -1;38918 -1;39087 -1;39231 -1;39400 -1;39569 -1;3\
    9765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08662 B10368.141;17786 B10368.142;19550 B10368.143;19605 B10368.144;20953 B10368.145;22764 B10\
    368.146;26773 B10368.147;26839 B10368.148;30776 B10368.149;22955 B10368.150;27014 B10368.151;2\
    7052 B10368.152;31017 B10368.153;30530 B10368.154;36817 B10368.155;36863 B10368.156;37924 B103\
    68.157;32091 B10368.158;32276 B10368.159;32680 B10368.160;33239 B10368.161;38157 B10368.162;38\
    191 B10368.163;38729 B10368.164;38766 B10368.165;38298 B10368.166;38839 B10368.167;38918 B1036\
    8.168;39087 B10368.169;39231 B10368.170;39400 B10368.171;39569 B10368.172;39765 B10368.173"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-864673) 33554432, degreeTerms% "08656 1;08661 -\
    1;18155 -1;19550 -1;20072 -1;20953 -1;24811 -1;26773 -1;28201 -1;30776 -1;26542 -1;27014 -1;30\
    891 -1;31017 -1;34878 -1;36817 -1;37873 -1;37924 -1;27645 -1;32276 -1;29765 -1;33239 -1;35024 \
    -1;38191 -1;37150 -1;38766 -1;38796 -1;38839 -1;38996 -1;39087 -1;39309 -1;39400 -1;39660 -1;3\
    9765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08661 B10368.141;18155 B10368.174;19550 B10368.143;20072 B10368.175;20953 B10368.145;24811 B10\
    368.176;26773 B10368.147;28201 B10368.177;30776 B10368.149;26542 B10368.178;27014 B10368.151;3\
    0891 B10368.179;31017 B10368.153;34878 B10368.180;36817 B10368.155;37873 B10368.181;37924 B103\
    68.157;27645 B10368.182;32276 B10368.159;29765 B10368.183;33239 B10368.161;35024 B10368.184;38\
    191 B10368.163;37150 B10368.185;38766 B10368.165;38796 B10368.186;38839 B10368.167;38996 B1036\
    8.187;39087 B10368.169;39309 B10368.188;39400 B10368.171;39660 B10368.189;39765 B10368.173"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-134973) 8388608, degreeTerms% "08656 1;0866\
    0 -1;18542 -1;19605 -1;20072 -1;20953 -1;26428 -1;26839 -1;28201 -1;30776 -1;26718 -1;2705\
    2 -1;30891 -1;31017 -1;36779 -1;36863 -1;37873 -1;37924 -1;28512 -1;32680 -1;29765 -1;3323\
    9 -1;37061 -1;38729 -1;37150 -1;38766 -1;38875 -1;38918 -1;38996 -1;39087 -1;39478 -1;3956\
    9 -1;39660 -1;39765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08660 B10368.141;18542 B10368.190;19605 B10368.144;20072 B10368.175;20953 B10368.145;26428 B10\
    368.191;26839 B10368.148;28201 B10368.177;30776 B10368.149;26718 B10368.192;27052 B10368.152;3\
    0891 B10368.179;31017 B10368.153;36779 B10368.193;36863 B10368.156;37873 B10368.181;37924 B103\
    68.157;28512 B10368.194;32680 B10368.160;29765 B10368.183;33239 B10368.161;37061 B10368.195;38\
    729 B10368.164;37150 B10368.185;38766 B10368.165;38875 B10368.196;38918 B10368.168;38996 B1036\
    8.187;39087 B10368.169;39478 B10368.197;39569 B10368.172;39660 B10368.189;39765 B10368.173"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-522891) 67108864, degreeTerms% "08656 1;08659 -\
    1;21888 -1;22764 -1;24811 -1;26773 -1;26428 -1;26839 -1;28201 -1;30776 -1;28184 -1;30530 -1;34\
    878 -1;36817 -1;36779 -1;36863 -1;37873 -1;37924 -1;32262 -1;38157 -1;35024 -1;38191 -1;37061 \
    -1;38729 -1;37150 -1;38766 -1;39153 -1;39231 -1;39309 -1;39400 -1;39478 -1;39569 -1;39660 -1;3\
    9765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08659 B10368.141;21888 B10368.198;22764 B10368.146;24811 B10368.176;26773 B10368.147;26428 B10\
    368.191;26839 B10368.148;28201 B10368.177;30776 B10368.149;28184 B10368.199;30530 B10368.154;3\
    4878 B10368.180;36817 B10368.155;36779 B10368.193;36863 B10368.156;37873 B10368.181;37924 B103\
    68.157;32262 B10368.200;38157 B10368.162;35024 B10368.184;38191 B10368.163;37061 B10368.195;38\
    729 B10368.164;37150 B10368.185;38766 B10368.165;39153 B10368.201;39231 B10368.170;39309 B1036\
    8.188;39400 B10368.171;39478 B10368.197;39569 B10368.172;39660 B10368.189;39765 B10368.173"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-348357) 67108864, degreeTerms% "08656 1;08658 -\
    1;22522 -1;22955 -1;26542 -1;27014 -1;26718 -1;27052 -1;30891 -1;31017 -1;28184 -1;30530 -1;34\
    878 -1;36817 -1;36779 -1;36863 -1;37873 -1;37924 -1;38256 -1;38298 -1;38796 -1;38839 -1;38875 \
    -1;38918 -1;38996 -1;39087 -1;39153 -1;39231 -1;39309 -1;39400 -1;39478 -1;39569 -1;39660 -1;3\
    9765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08658 B10368.141;22522 B10368.202;22955 B10368.150;26542 B10368.178;27014 B10368.151;26718 B10\
    368.192;27052 B10368.152;30891 B10368.179;31017 B10368.153;28184 B10368.199;30530 B10368.154;3\
    4878 B10368.180;36817 B10368.155;36779 B10368.193;36863 B10368.156;37873 B10368.181;37924 B103\
    68.157;38256 B10368.203;38298 B10368.166;38796 B10368.186;38839 B10368.167;38875 B10368.196;38\
    918 B10368.168;38996 B10368.187;39087 B10368.169;39153 B10368.201;39231 B10368.170;39309 B1036\
    8.188;39400 B10368.171;39478 B10368.197;39569 B10368.172;39660 B10368.189;39765 B10368.173"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-283911) 67108864, degreeTerms% "08656 1;08657 -\
    1;26527 -1;32091 -1;27645 -1;32276 -1;28512 -1;32680 -1;29765 -1;33239 -1;32262 -1;38157 -1;35\
    024 -1;38191 -1;37061 -1;38729 -1;37150 -1;38766 -1;38256 -1;38298 -1;38796 -1;38839 -1;38875 \
    -1;38918 -1;38996 -1;39087 -1;39153 -1;39231 -1;39309 -1;39400 -1;39478 -1;39569 -1;39660 -1;3\
    9765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08657 B10368.141;26527 B10368.204;32091 B10368.158;27645 B10368.182;32276 B10368.159;28512 B10\
    368.194;32680 B10368.160;29765 B10368.183;33239 B10368.161;32262 B10368.200;38157 B10368.162;3\
    5024 B10368.184;38191 B10368.163;37061 B10368.195;38729 B10368.164;37150 B10368.185;38766 B103\
    68.165;38256 B10368.203;38298 B10368.166;38796 B10368.186;38839 B10368.167;38875 B10368.196;38\
    918 B10368.168;38996 B10368.187;39087 B10368.169;39153 B10368.201;39231 B10368.170;39309 B1036\
    8.188;39400 B10368.171;39478 B10368.197;39569 B10368.172;39660 B10368.189;39765 B10368.173"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03003 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-32835) 8388608, degreeTerms% "03003 1;03005 -1;\
    08669 -1;10089 -1;10646 -1;11337 -1;12619 -1;13270 -1;13757 -1;14204 -1;13471 -1;14620 -1;1477\
    6 -1;15012 -1;14796 -1;15034 -1;15235 -1;15397 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03005 B10368.109;08669 B10368.110;10089 B10368.111;10646 B10368.112;11337 B10368.113;12619 B10\
    368.205;13270 B10368.115;13757 B10368.116;14204 B10368.117;13471 B10368.118;14620 B10368.119;1\
    4776 B10368.120;15012 B10368.121;14796 B10368.206;15034 B10368.123;15235 B10368.124;15397 B103\
    68.125"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03003 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (48795) 67108864, degreeTerms% "03003 1;03017 -1;\
    05776 -1;10089 -1;07977 -1;11337 -1;08003 -1;13270 -1;10867 -1;14204 -1;10173 -1;14620 -1;1330\
    1 -1;15012 -1;11409 -1;15034 -1;14223 -1;15397 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03017 B10368.109;05776 B10368.126;07977 B10368.127;08003 B10368.128;10867 B10368.129;10089 B10\
    368.111;11337 B10368.113;13270 B10368.115;14204 B10368.117;10173 B10368.130;13301 B10368.131;1\
    1409 B10368.132;14223 B10368.133;14620 B10368.119;15012 B10368.121;15034 B10368.123;15397 B103\
    68.125"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03003 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-646783) 33554432, degreeTerms% "03003 1;03012 \
    -1;06630 -1;10646 -1;07977 -1;11337 -1;10273 -1;13757 -1;10867 -1;14204 -1;12718 -1;14776 -1;1\
    3301 -1;15012 -1;13777 -1;15235 -1;14223 -1;15397 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03012 B10368.109;06630 B10368.134;07977 B10368.127;10273 B10368.135;10867 B10368.129;10646 B10\
    368.112;11337 B10368.113;13757 B10368.116;14204 B10368.117;12718 B10368.136;13301 B10368.131;1\
    3777 B10368.137;14223 B10368.133;14776 B10368.120;15012 B10368.121;15235 B10368.124;15397 B103\
    68.125"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03003 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-598709) 67108864, degreeTerms% "03003 1;03008 \
    -1;06538 -1;12619 -1;08003 -1;13270 -1;10273 -1;13757 -1;10867 -1;14204 -1;10601 -1;14796 -1;1\
    1409 -1;15034 -1;13777 -1;15235 -1;14223 -1;15397 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03008 B10368.109;06538 B10368.138;08003 B10368.128;10273 B10368.135;10867 B10368.129;12619 B10\
    368.205;13270 B10368.115;13757 B10368.116;14204 B10368.117;10601 B10368.139;11409 B10368.132;1\
    3777 B10368.137;14223 B10368.133;14796 B10368.206;15034 B10368.123;15235 B10368.124;15397 B103\
    68.125"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03003 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2927423) 67108864, degreeTerms% "03003 1;0\
    3004 -1;08882 -1;13471 -1;10173 -1;14620 -1;12718 -1;14776 -1;13301 -1;15012 -1;10601 -1;1\
    4796 -1;11409 -1;15034 -1;13777 -1;15235 -1;14223 -1;15397 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03004 B10368.109;08882 B10368.140;10173 B10368.130;12718 B10368.136;13301 B10368.131;10601 B10\
    368.139;11409 B10368.132;13777 B10368.137;14223 B10368.133;13471 B10368.118;14620 B10368.119;1\
    4776 B10368.120;15012 B10368.121;14796 B10368.206;15034 B10368.123;15235 B10368.124;15397 B103\
    68.125"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-876135) 33554432, degreeTerms% "08663 1;08\
    669 -1;17787 -1;19551 -1;19606 -1;20954 -1;22755 -1;26774 -1;26840 -1;30777 -1;22956 -1;27\
    015 -1;27054 -1;31019 -1;30520 -1;36818 -1;36865 -1;37926 -1;32097 -1;32284 -1;32685 -1;33\
    248 -1;38158 -1;38198 -1;38730 -1;38774 -1;38299 -1;38840 -1;38919 -1;39088 -1;39232 -1;39\
    401 -1;39570 -1;39766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08669 B10368.141;17787 B10368.142;19551 B10368.143;19606 B10368.144;20954 B10368.145;22755 B10\
    368.146;26774 B10368.147;26840 B10368.148;30777 B10368.149;22956 B10368.150;27015 B10368.207;2\
    7054 B10368.152;31019 B10368.153;30520 B10368.154;36818 B10368.155;36865 B10368.156;37926 B103\
    68.157;32097 B10368.158;32284 B10368.159;32685 B10368.160;33248 B10368.161;38158 B10368.208;38\
    198 B10368.163;38730 B10368.209;38774 B10368.165;38299 B10368.166;38840 B10368.167;38919 B1036\
    8.168;39088 B10368.169;39232 B10368.170;39401 B10368.171;39570 B10368.172;39766 B10368.173"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1383649) 67108864, degreeTerms% "08663 1;0\
    8668 -1;18160 -1;19551 -1;20077 -1;20954 -1;24815 -1;26774 -1;28208 -1;30777 -1;26543 -1;2\
    7015 -1;30892 -1;31019 -1;34880 -1;36818 -1;37874 -1;37926 -1;27653 -1;32284 -1;29773 -1;3\
    3248 -1;35027 -1;38198 -1;37158 -1;38774 -1;38797 -1;38840 -1;38997 -1;39088 -1;39310 -1;3\
    9401 -1;39661 -1;39766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08668 B10368.141;18160 B10368.174;19551 B10368.143;20077 B10368.175;20954 B10368.145;24815 B10\
    368.176;26774 B10368.147;28208 B10368.177;30777 B10368.149;26543 B10368.178;27015 B10368.207;3\
    0892 B10368.179;31019 B10368.153;34880 B10368.180;36818 B10368.155;37874 B10368.181;37926 B103\
    68.157;27653 B10368.182;32284 B10368.159;29773 B10368.183;33248 B10368.161;35027 B10368.184;38\
    198 B10368.163;37158 B10368.185;38774 B10368.165;38797 B10368.186;38840 B10368.167;38997 B1036\
    8.187;39088 B10368.169;39310 B10368.188;39401 B10368.171;39661 B10368.189;39766 B10368.173"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-221375) 2097152, degreeTerms% "08663 1;08667 -\
    1;18543 -1;19606 -1;20077 -1;20954 -1;26429 -1;26840 -1;28208 -1;30777 -1;26719 -1;27054 -1;30\
    892 -1;31019 -1;36780 -1;36865 -1;37874 -1;37926 -1;28517 -1;32685 -1;29773 -1;33248 -1;37069 \
    -1;38730 -1;37158 -1;38774 -1;38876 -1;38919 -1;38997 -1;39088 -1;39479 -1;39570 -1;39661 -1;3\
    9766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08667 B10368.141;18543 B10368.190;19606 B10368.144;20077 B10368.175;20954 B10368.145;26429 B10\
    368.191;26840 B10368.148;28208 B10368.177;30777 B10368.149;26719 B10368.192;27054 B10368.152;3\
    0892 B10368.179;31019 B10368.153;36780 B10368.193;36865 B10368.156;37874 B10368.181;37926 B103\
    68.157;28517 B10368.194;32685 B10368.160;29773 B10368.183;33248 B10368.161;37069 B10368.195;38\
    730 B10368.209;37158 B10368.185;38774 B10368.165;38876 B10368.196;38919 B10368.168;38997 B1036\
    8.187;39088 B10368.169;39479 B10368.197;39570 B10368.172;39661 B10368.189;39766 B10368.173"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10400


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5171149) 67108864, degreeTerms% "08663 1;08\
    666 -1;21862 -1;22755 -1;24815 -1;26774 -1;26429 -1;26840 -1;28208 -1;30777 -1;28142 -1;30\
    520 -1;34880 -1;36818 -1;36780 -1;36865 -1;37874 -1;37926 -1;32235 -1;38158 -1;35027 -1;38\
    198 -1;37069 -1;38730 -1;37158 -1;38774 -1;39154 -1;39232 -1;39310 -1;39401 -1;39479 -1;39\
    570 -1;39661 -1;39766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08666 B10368.141;21862 B10368.198;22755 B10368.146;24815 B10368.176;26774 B10368.147;26429 B10\
    368.191;26840 B10368.148;28208 B10368.177;30777 B10368.149;28142 B10368.199;30520 B10368.154;3\
    4880 B10368.180;36818 B10368.155;36780 B10368.193;36865 B10368.156;37874 B10368.181;37926 B103\
    68.157;32235 B10368.200;38158 B10368.208;35027 B10368.184;38198 B10368.163;37069 B10368.195;38\
    730 B10368.209;37158 B10368.185;38774 B10368.165;39154 B10368.201;39232 B10368.170;39310 B1036\
    8.188;39401 B10368.171;39479 B10368.197;39570 B10368.172;39661 B10368.189;39766 B10368.173"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3219869) 67108864, degreeTerms% "08663 1;08\
    665 -1;22523 -1;22956 -1;26543 -1;27015 -1;26719 -1;27054 -1;30892 -1;31019 -1;28142 -1;30\
    520 -1;34880 -1;36818 -1;36780 -1;36865 -1;37874 -1;37926 -1;38257 -1;38299 -1;38797 -1;38\
    840 -1;38876 -1;38919 -1;38997 -1;39088 -1;39154 -1;39232 -1;39310 -1;39401 -1;39479 -1;39\
    570 -1;39661 -1;39766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08665 B10368.141;22523 B10368.202;22956 B10368.150;26543 B10368.178;27015 B10368.207;26719 B10\
    368.192;27054 B10368.152;30892 B10368.179;31019 B10368.153;28142 B10368.199;30520 B10368.154;3\
    4880 B10368.180;36818 B10368.155;36780 B10368.193;36865 B10368.156;37874 B10368.181;37926 B103\
    68.157;38257 B10368.203;38299 B10368.166;38797 B10368.186;38840 B10368.167;38876 B10368.196;38\
    919 B10368.168;38997 B10368.187;39088 B10368.169;39154 B10368.201;39232 B10368.170;39310 B1036\
    8.188;39401 B10368.171;39479 B10368.197;39570 B10368.172;39661 B10368.189;39766 B10368.173"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4986905) 67108864, degreeTerms% "08663 1;08\
    664 -1;26531 -1;32097 -1;27653 -1;32284 -1;28517 -1;32685 -1;29773 -1;33248 -1;32235 -1;38\
    158 -1;35027 -1;38198 -1;37069 -1;38730 -1;37158 -1;38774 -1;38257 -1;38299 -1;38797 -1;38\
    840 -1;38876 -1;38919 -1;38997 -1;39088 -1;39154 -1;39232 -1;39310 -1;39401 -1;39479 -1;39\
    570 -1;39661 -1;39766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08664 B10368.141;26531 B10368.204;32097 B10368.158;27653 B10368.182;32284 B10368.159;28517 B10\
    368.194;32685 B10368.160;29773 B10368.183;33248 B10368.161;32235 B10368.200;38158 B10368.208;3\
    5027 B10368.184;38198 B10368.163;37069 B10368.195;38730 B10368.209;37158 B10368.185;38774 B103\
    68.165;38257 B10368.203;38299 B10368.166;38797 B10368.186;38840 B10368.167;38876 B10368.196;38\
    919 B10368.168;38997 B10368.187;39088 B10368.169;39154 B10368.201;39232 B10368.170;39310 B1036\
    8.188;39401 B10368.171;39479 B10368.197;39570 B10368.172;39661 B10368.189;39766 B10368.173"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-812241) 67108864, degreeTerms% "08670 1;08676 -\
    1;17788 -1;19553 -1;19608 -1;20955 -1;22766 -1;26776 -1;26842 -1;30778 -1;22958 -1;27016 -1;27\
    055 -1;31020 -1;30532 -1;36819 -1;36866 -1;37927 -1;32096 -1;32283 -1;32684 -1;33247 -1;38159 \
    -1;38199 -1;38731 -1;38775 -1;38300 -1;38841 -1;38920 -1;39089 -1;39233 -1;39402 -1;39571 -1;3\
    9767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08676 B10368.141;17788 B10368.142;19553 B10368.143;19608 B10368.144;20955 B10368.145;22766 B10\
    368.146;26776 B10368.147;26842 B10368.148;30778 B10368.149;22958 B10368.150;27016 B10368.151;2\
    7055 B10368.152;31020 B10368.153;30532 B10368.154;36819 B10368.155;36866 B10368.156;37927 B103\
    68.157;32096 B10368.158;32283 B10368.159;32684 B10368.160;33247 B10368.161;38159 B10368.208;38\
    199 B10368.163;38731 B10368.209;38775 B10368.165;38300 B10368.166;38841 B10368.167;38920 B1036\
    8.168;39089 B10368.169;39233 B10368.170;39402 B10368.171;39571 B10368.172;39767 B10368.173"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2044047) 67108864, degreeTerms% "08670 1;08\
    675 -1;18161 -1;19553 -1;20078 -1;20955 -1;24818 -1;26776 -1;28209 -1;30778 -1;26544 -1;27\
    016 -1;30893 -1;31020 -1;34883 -1;36819 -1;37875 -1;37927 -1;27651 -1;32283 -1;29772 -1;33\
    247 -1;35029 -1;38199 -1;37159 -1;38775 -1;38798 -1;38841 -1;38998 -1;39089 -1;39311 -1;39\
    402 -1;39662 -1;39767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08675 B10368.141;18161 B10368.174;19553 B10368.143;20078 B10368.175;20955 B10368.145;24818 B10\
    368.176;26776 B10368.147;28209 B10368.177;30778 B10368.149;26544 B10368.178;27016 B10368.151;3\
    0893 B10368.179;31020 B10368.153;34883 B10368.180;36819 B10368.155;37875 B10368.181;37927 B103\
    68.157;27651 B10368.182;32283 B10368.159;29772 B10368.183;33247 B10368.161;35029 B10368.184;38\
    199 B10368.163;37159 B10368.185;38775 B10368.165;38798 B10368.186;38841 B10368.167;38998 B1036\
    8.187;39089 B10368.169;39311 B10368.188;39402 B10368.171;39662 B10368.189;39767 B10368.173"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1912655) 67108864, degreeTerms% "08670 1;08\
    674 -1;18544 -1;19608 -1;20078 -1;20955 -1;26430 -1;26842 -1;28209 -1;30778 -1;26720 -1;27\
    055 -1;30893 -1;31020 -1;36781 -1;36866 -1;37875 -1;37927 -1;28515 -1;32684 -1;29772 -1;33\
    247 -1;37070 -1;38731 -1;37159 -1;38775 -1;38877 -1;38920 -1;38998 -1;39089 -1;39480 -1;39\
    571 -1;39662 -1;39767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08674 B10368.141;18544 B10368.190;19608 B10368.144;20078 B10368.175;20955 B10368.145;26430 B10\
    368.191;26842 B10368.148;28209 B10368.177;30778 B10368.149;26720 B10368.192;27055 B10368.152;3\
    0893 B10368.179;31020 B10368.153;36781 B10368.193;36866 B10368.156;37875 B10368.181;37927 B103\
    68.157;28515 B10368.194;32684 B10368.160;29772 B10368.183;33247 B10368.161;37070 B10368.195;38\
    731 B10368.209;37159 B10368.185;38775 B10368.165;38877 B10368.196;38920 B10368.168;38998 B1036\
    8.187;39089 B10368.169;39480 B10368.197;39571 B10368.172;39662 B10368.189;39767 B10368.173"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3049171) 67108864, degreeTerms% "08670 1;08\
    673 -1;21889 -1;22766 -1;24818 -1;26776 -1;26430 -1;26842 -1;28209 -1;30778 -1;28185 -1;30\
    532 -1;34883 -1;36819 -1;36781 -1;36866 -1;37875 -1;37927 -1;32248 -1;38159 -1;35029 -1;38\
    199 -1;37070 -1;38731 -1;37159 -1;38775 -1;39155 -1;39233 -1;39311 -1;39402 -1;39480 -1;39\
    571 -1;39662 -1;39767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08673 B10368.141;21889 B10368.198;22766 B10368.146;24818 B10368.176;26776 B10368.147;26430 B10\
    368.191;26842 B10368.148;28209 B10368.177;30778 B10368.149;28185 B10368.199;30532 B10368.154;3\
    4883 B10368.180;36819 B10368.155;36781 B10368.193;36866 B10368.156;37875 B10368.181;37927 B103\
    68.157;32248 B10368.200;38159 B10368.208;35029 B10368.184;38199 B10368.163;37070 B10368.195;38\
    731 B10368.209;37159 B10368.185;38775 B10368.165;39155 B10368.201;39233 B10368.170;39311 B1036\
    8.188;39402 B10368.171;39480 B10368.197;39571 B10368.172;39662 B10368.189;39767 B10368.173"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-916837) 33554432, degreeTerms% "08670 1;08672 -\
    1;22524 -1;22958 -1;26544 -1;27016 -1;26720 -1;27055 -1;30893 -1;31020 -1;28185 -1;30532 -1;34\
    883 -1;36819 -1;36781 -1;36866 -1;37875 -1;37927 -1;38258 -1;38300 -1;38798 -1;38841 -1;38877 \
    -1;38920 -1;38998 -1;39089 -1;39155 -1;39233 -1;39311 -1;39402 -1;39480 -1;39571 -1;39662 -1;3\
    9767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08672 B10368.141;22524 B10368.202;22958 B10368.150;26544 B10368.178;27016 B10368.151;26720 B10\
    368.192;27055 B10368.152;30893 B10368.179;31020 B10368.153;28185 B10368.199;30532 B10368.154;3\
    4883 B10368.180;36819 B10368.155;36781 B10368.193;36866 B10368.156;37875 B10368.181;37927 B103\
    68.157;38258 B10368.203;38300 B10368.166;38798 B10368.186;38841 B10368.167;38877 B10368.196;38\
    920 B10368.168;38998 B10368.187;39089 B10368.169;39155 B10368.201;39233 B10368.170;39311 B1036\
    8.188;39402 B10368.171;39480 B10368.197;39571 B10368.172;39662 B10368.189;39767 B10368.173"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-727239) 16777216, degreeTerms% "08670 1;08671 -\
    1;26501 -1;32096 -1;27651 -1;32283 -1;28515 -1;32684 -1;29772 -1;33247 -1;32248 -1;38159 -1;35\
    029 -1;38199 -1;37070 -1;38731 -1;37159 -1;38775 -1;38258 -1;38300 -1;38798 -1;38841 -1;38877 \
    -1;38920 -1;38998 -1;39089 -1;39155 -1;39233 -1;39311 -1;39402 -1;39480 -1;39571 -1;39662 -1;3\
    9767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08671 B10368.141;26501 B10368.204;32096 B10368.158;27651 B10368.182;32283 B10368.159;28515 B10\
    368.194;32684 B10368.160;29772 B10368.183;33247 B10368.161;32248 B10368.200;38159 B10368.208;3\
    5029 B10368.184;38199 B10368.163;37070 B10368.195;38731 B10368.209;37159 B10368.185;38775 B103\
    68.165;38258 B10368.203;38300 B10368.166;38798 B10368.186;38841 B10368.167;38877 B10368.196;38\
    920 B10368.168;38998 B10368.187;39089 B10368.169;39155 B10368.201;39233 B10368.170;39311 B1036\
    8.188;39402 B10368.171;39480 B10368.197;39571 B10368.172;39662 B10368.189;39767 B10368.173"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02822 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-417825) 33554432, degreeTerms% "02822 1;02824 -\
    1;08683 -1;10061 -1;10443 -1;11265 -1;12603 -1;13154 -1;13637 -1;14066 -1;13504 -1;14608 -1;14\
    691 -1;14895 -1;14788 -1;14968 -1;15140 -1;15302 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02824 B10368.109;08683 B10368.110;10061 B10368.210;10443 B10368.112;11265 B10368.113;12603 B10\
    368.114;13154 B10368.115;13637 B10368.116;14066 B10368.117;13504 B10368.118;14608 B10368.211;1\
    4691 B10368.120;14895 B10368.121;14788 B10368.122;14968 B10368.212;15140 B10368.124;15302 B103\
    68.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02822 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-482421) 67108864, degreeTerms% "02822 1;02836 \
    -1;05701 -1;10061 -1;07881 -1;11265 -1;07925 -1;13154 -1;10747 -1;14066 -1;10119 -1;14608 -1;1\
    3203 -1;14895 -1;11354 -1;14968 -1;14123 -1;15302 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02836 B10368.109;05701 B10368.126;07881 B10368.127;07925 B10368.128;10747 B10368.129;10061 B10\
    368.210;11265 B10368.113;13154 B10368.115;14066 B10368.117;10119 B10368.130;13203 B10368.131;1\
    1354 B10368.132;14123 B10368.133;14608 B10368.211;14895 B10368.121;14968 B10368.212;15302 B103\
    68.125"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02822 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-89365) 4194304, degreeTerms% "02822 1;0283\
    1 -1;06441 -1;10443 -1;07881 -1;11265 -1;10228 -1;13637 -1;10747 -1;14066 -1;12658 -1;1469\
    1 -1;13203 -1;14895 -1;13676 -1;15140 -1;14123 -1;15302 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02831 B10368.109;06441 B10368.134;07881 B10368.127;10228 B10368.135;10747 B10368.129;10443 B10\
    368.112;11265 B10368.113;13637 B10368.116;14066 B10368.117;12658 B10368.136;13203 B10368.131;1\
    3676 B10368.137;14123 B10368.133;14691 B10368.120;14895 B10368.121;15140 B10368.124;15302 B103\
    68.125"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02822 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-740745) 67108864, degreeTerms% "02822 1;02827 \
    -1;06601 -1;12603 -1;07925 -1;13154 -1;10228 -1;13637 -1;10747 -1;14066 -1;10664 -1;14788 -1;1\
    1354 -1;14968 -1;13676 -1;15140 -1;14123 -1;15302 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02827 B10368.109;06601 B10368.138;07925 B10368.128;10228 B10368.135;10747 B10368.129;12603 B10\
    368.114;13154 B10368.115;13637 B10368.116;14066 B10368.117;10664 B10368.139;11354 B10368.132;1\
    3676 B10368.137;14123 B10368.133;14788 B10368.122;14968 B10368.212;15140 B10368.124;15302 B103\
    68.125"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02822 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-695371) 67108864, degreeTerms% "02822 1;02823 \
    -1;08847 -1;13504 -1;10119 -1;14608 -1;12658 -1;14691 -1;13203 -1;14895 -1;10664 -1;14788 -1;1\
    1354 -1;14968 -1;13676 -1;15140 -1;14123 -1;15302 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02823 B10368.109;08847 B10368.140;10119 B10368.130;12658 B10368.136;13203 B10368.131;10664 B10\
    368.139;11354 B10368.132;13676 B10368.137;14123 B10368.133;13504 B10368.118;14608 B10368.211;1\
    4691 B10368.120;14895 B10368.121;14788 B10368.122;14968 B10368.212;15140 B10368.124;15302 B103\
    68.125"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-32951) 33554432, degreeTerms% "08677 1;08683 -\
    1;17789 -1;19554 -1;19609 -1;20956 -1;22770 -1;26777 -1;26843 -1;30779 -1;22962 -1;27017 -1;27\
    056 -1;31021 -1;30539 -1;36821 -1;36867 -1;37929 -1;32083 -1;32266 -1;32646 -1;33228 -1;38147 \
    -1;38183 -1;38723 -1;38749 -1;38303 -1;38845 -1;38924 -1;39090 -1;39234 -1;39403 -1;39572 -1;3\
    9768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08683 B10368.141;17789 B10368.142;19554 B10368.143;19609 B10368.144;20956 B10368.145;22770 B10\
    368.146;26777 B10368.147;26843 B10368.148;30779 B10368.149;22962 B10368.150;27017 B10368.151;2\
    7056 B10368.152;31021 B10368.153;30539 B10368.154;36821 B10368.213;36867 B10368.156;37929 B103\
    68.157;32083 B10368.158;32266 B10368.159;32646 B10368.160;33228 B10368.161;38147 B10368.162;38\
    183 B10368.163;38723 B10368.164;38749 B10368.165;38303 B10368.166;38845 B10368.167;38924 B1036\
    8.168;39090 B10368.169;39234 B10368.170;39403 B10368.171;39572 B10368.172;39768 B10368.173"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-182695) 33554432, degreeTerms% "08677 1;08\
    682 -1;18156 -1;19554 -1;20065 -1;20956 -1;24812 -1;26777 -1;28191 -1;30779 -1;26546 -1;27\
    017 -1;30894 -1;31021 -1;34879 -1;36821 -1;37876 -1;37929 -1;27636 -1;32266 -1;29755 -1;33\
    228 -1;35013 -1;38183 -1;37129 -1;38749 -1;38802 -1;38845 -1;38999 -1;39090 -1;39312 -1;39\
    403 -1;39663 -1;39768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08682 B10368.141;18156 B10368.174;19554 B10368.143;20065 B10368.175;20956 B10368.145;24812 B10\
    368.176;26777 B10368.147;28191 B10368.177;30779 B10368.149;26546 B10368.178;27017 B10368.151;3\
    0894 B10368.179;31021 B10368.153;34879 B10368.180;36821 B10368.213;37876 B10368.181;37929 B103\
    68.157;27636 B10368.182;32266 B10368.159;29755 B10368.183;33228 B10368.161;35013 B10368.184;38\
    183 B10368.163;37129 B10368.185;38749 B10368.165;38802 B10368.186;38845 B10368.167;38999 B1036\
    8.187;39090 B10368.169;39312 B10368.188;39403 B10368.171;39663 B10368.189;39768 B10368.173"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10416


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (9899) 4194304, degreeTerms% "08677 1;08681 -1;18\
    516 -1;19609 -1;20065 -1;20956 -1;26431 -1;26843 -1;28191 -1;30779 -1;26722 -1;27056 -1;30894 \
    -1;31021 -1;36782 -1;36867 -1;37876 -1;37929 -1;28482 -1;32646 -1;29755 -1;33228 -1;37056 -1;3\
    8723 -1;37129 -1;38749 -1;38881 -1;38924 -1;38999 -1;39090 -1;39481 -1;39572 -1;39663 -1;3976\
    8 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08681 B10368.141;18516 B10368.190;19609 B10368.144;20065 B10368.175;20956 B10368.145;26431 B10\
    368.191;26843 B10368.148;28191 B10368.177;30779 B10368.149;26722 B10368.192;27056 B10368.152;3\
    0894 B10368.179;31021 B10368.153;36782 B10368.193;36867 B10368.156;37876 B10368.181;37929 B103\
    68.157;28482 B10368.194;32646 B10368.160;29755 B10368.183;33228 B10368.161;37056 B10368.195;38\
    723 B10368.164;37129 B10368.185;38749 B10368.165;38881 B10368.196;38924 B10368.168;38999 B1036\
    8.187;39090 B10368.169;39481 B10368.197;39572 B10368.172;39663 B10368.189;39768 B10368.173"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-30719) 4194304, degreeTerms% "08677 1;0868\
    0 -1;21890 -1;22770 -1;24812 -1;26777 -1;26431 -1;26843 -1;28191 -1;30779 -1;28186 -1;3053\
    9 -1;34879 -1;36821 -1;36782 -1;36867 -1;37876 -1;37929 -1;32257 -1;38147 -1;35013 -1;3818\
    3 -1;37056 -1;38723 -1;37129 -1;38749 -1;39156 -1;39234 -1;39312 -1;39403 -1;39481 -1;3957\
    2 -1;39663 -1;39768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08680 B10368.141;21890 B10368.198;22770 B10368.146;24812 B10368.176;26777 B10368.147;26431 B10\
    368.191;26843 B10368.148;28191 B10368.177;30779 B10368.149;28186 B10368.199;30539 B10368.154;3\
    4879 B10368.180;36821 B10368.213;36782 B10368.193;36867 B10368.156;37876 B10368.181;37929 B103\
    68.157;32257 B10368.200;38147 B10368.162;35013 B10368.184;38183 B10368.163;37056 B10368.195;38\
    723 B10368.164;37129 B10368.185;38749 B10368.165;39156 B10368.201;39234 B10368.170;39312 B1036\
    8.188;39403 B10368.171;39481 B10368.197;39572 B10368.172;39663 B10368.189;39768 B10368.173"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-317647) 33554432, degreeTerms% "08677 1;08679 -\
    1;22528 -1;22962 -1;26546 -1;27017 -1;26722 -1;27056 -1;30894 -1;31021 -1;28186 -1;30539 -1;34\
    879 -1;36821 -1;36782 -1;36867 -1;37876 -1;37929 -1;38261 -1;38303 -1;38802 -1;38845 -1;38881 \
    -1;38924 -1;38999 -1;39090 -1;39156 -1;39234 -1;39312 -1;39403 -1;39481 -1;39572 -1;39663 -1;3\
    9768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08679 B10368.141;22528 B10368.202;22962 B10368.150;26546 B10368.178;27017 B10368.151;26722 B10\
    368.192;27056 B10368.152;30894 B10368.179;31021 B10368.153;28186 B10368.199;30539 B10368.154;3\
    4879 B10368.180;36821 B10368.213;36782 B10368.193;36867 B10368.156;37876 B10368.181;37929 B103\
    68.157;38261 B10368.203;38303 B10368.166;38802 B10368.186;38845 B10368.167;38881 B10368.196;38\
    924 B10368.168;38999 B10368.187;39090 B10368.169;39156 B10368.201;39234 B10368.170;39312 B1036\
    8.188;39403 B10368.171;39481 B10368.197;39572 B10368.172;39663 B10368.189;39768 B10368.173"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1202617) 67108864, degreeTerms% "08677 1;08\
    678 -1;26516 -1;32083 -1;27636 -1;32266 -1;28482 -1;32646 -1;29755 -1;33228 -1;32257 -1;38\
    147 -1;35013 -1;38183 -1;37056 -1;38723 -1;37129 -1;38749 -1;38261 -1;38303 -1;38802 -1;38\
    845 -1;38881 -1;38924 -1;38999 -1;39090 -1;39156 -1;39234 -1;39312 -1;39403 -1;39481 -1;39\
    572 -1;39663 -1;39768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08678 B10368.141;26516 B10368.204;32083 B10368.158;27636 B10368.182;32266 B10368.159;28482 B10\
    368.194;32646 B10368.160;29755 B10368.183;33228 B10368.161;32257 B10368.200;38147 B10368.162;3\
    5013 B10368.184;38183 B10368.163;37056 B10368.195;38723 B10368.164;37129 B10368.185;38749 B103\
    68.165;38261 B10368.203;38303 B10368.166;38802 B10368.186;38845 B10368.167;38881 B10368.196;38\
    924 B10368.168;38999 B10368.187;39090 B10368.169;39156 B10368.201;39234 B10368.170;39312 B1036\
    8.188;39403 B10368.171;39481 B10368.197;39572 B10368.172;39663 B10368.189;39768 B10368.173"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02841 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-999307) 67108864, degreeTerms% "02841 1;02842 -\
    1;08690 -1;10068 -1;10632 -1;11311 -1;12653 -1;13198 -1;13670 -1;14117 -1;13511 -1;14612 -1;14\
    730 -1;14964 -1;14703 -1;14907 -1;15146 -1;15308 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02842 B10368.109;08690 B10368.140;10068 B10368.130;12653 B10368.136;13198 B10368.131;10632 B10\
    368.139;11311 B10368.132;13670 B10368.137;14117 B10368.133;13511 B10368.214;14612 B10368.211;1\
    4703 B10368.120;14907 B10368.121;14730 B10368.122;14964 B10368.212;15146 B10368.124;15308 B103\
    68.125"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02841 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-211079) 67108864, degreeTerms% "02841 1;02856 -\
    1;05707 -1;10068 -1;07919 -1;11311 -1;07887 -1;13198 -1;10753 -1;14117 -1;10078 -1;14612 -1;13\
    159 -1;14964 -1;11276 -1;14907 -1;14071 -1;15308 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02856 B10368.109;05707 B10368.126;07887 B10368.127;07919 B10368.128;10753 B10368.129;10078 B10\
    368.210;11276 B10368.113;13159 B10368.115;14071 B10368.117;10068 B10368.130;13198 B10368.131;1\
    1311 B10368.132;14117 B10368.133;14612 B10368.211;14907 B10368.121;14964 B10368.212;15308 B103\
    68.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02841 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-286641) 33554432, degreeTerms% "02841 1;02847 -\
    1;06595 -1;10632 -1;07919 -1;11311 -1;10234 -1;13670 -1;10753 -1;14117 -1;12608 -1;14730 -1;13\
    159 -1;14964 -1;13643 -1;15146 -1;14071 -1;15308 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02847 B10368.109;06595 B10368.138;07919 B10368.128;10234 B10368.135;10753 B10368.129;12608 B10\
    368.114;13159 B10368.115;13643 B10368.116;14071 B10368.117;10632 B10368.139;11311 B10368.132;1\
    3670 B10368.137;14117 B10368.133;14730 B10368.122;14964 B10368.212;15146 B10368.124;15308 B103\
    68.125"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02841 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-73677) 67108864, degreeTerms% "02841 1;0285\
    1 -1;06447 -1;12653 -1;07887 -1;13198 -1;10234 -1;13670 -1;10753 -1;14117 -1;10454 -1;1470\
    3 -1;11276 -1;14907 -1;13643 -1;15146 -1;14071 -1;15308 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02851 B10368.109;06447 B10368.134;07887 B10368.127;10234 B10368.135;10753 B10368.129;10454 B10\
    368.112;11276 B10368.113;13643 B10368.116;14071 B10368.117;12653 B10368.136;13198 B10368.131;1\
    3670 B10368.137;14117 B10368.133;14703 B10368.120;14907 B10368.121;15146 B10368.124;15308 B103\
    68.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02841 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1001751) 67108864, degreeTerms% "02841 1;02844 \
    -1;08819 -1;13511 -1;10078 -1;14612 -1;12608 -1;14730 -1;13159 -1;14964 -1;10454 -1;14703 -1;1\
    1276 -1;14907 -1;13643 -1;15146 -1;14071 -1;15308 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02844 B10368.109;08819 B10368.110;10078 B10368.210;10454 B10368.112;11276 B10368.113;12608 B10\
    368.114;13159 B10368.115;13643 B10368.116;14071 B10368.117;13511 B10368.214;14612 B10368.211;1\
    4703 B10368.120;14907 B10368.121;14730 B10368.122;14964 B10368.212;15146 B10368.124;15308 B103\
    68.125"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1564747) 67108864, degreeTerms% "08684 1;08\
    690 -1;17790 -1;19555 -1;19613 -1;20957 -1;22767 -1;26778 -1;26847 -1;30780 -1;22963 -1;27\
    018 -1;27061 -1;31024 -1;30533 -1;36820 -1;36871 -1;37930 -1;32092 -1;32278 -1;32681 -1;33\
    241 -1;38158 -1;38193 -1;38730 -1;38767 -1;38305 -1;38847 -1;38928 -1;39091 -1;39235 -1;39\
    404 -1;39573 -1;39769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08690 B10368.141;17790 B10368.142;19555 B10368.143;19613 B10368.144;20957 B10368.145;22767 B10\
    368.146;26778 B10368.147;26847 B10368.148;30780 B10368.149;22963 B10368.150;27018 B10368.207;2\
    7061 B10368.152;31024 B10368.153;30533 B10368.154;36820 B10368.155;36871 B10368.156;37930 B103\
    68.157;32092 B10368.158;32278 B10368.159;32681 B10368.160;33241 B10368.161;38158 B10368.162;38\
    193 B10368.163;38730 B10368.164;38767 B10368.165;38305 B10368.166;38847 B10368.167;38928 B1036\
    8.168;39091 B10368.169;39235 B10368.170;39404 B10368.171;39573 B10368.172;39769 B10368.173"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-49261) 8388608, degreeTerms% "08684 1;0868\
    9 -1;18157 -1;19555 -1;20073 -1;20957 -1;24802 -1;26778 -1;28202 -1;30780 -1;26547 -1;2701\
    8 -1;30896 -1;31024 -1;34865 -1;36820 -1;37877 -1;37930 -1;27646 -1;32278 -1;29767 -1;3324\
    1 -1;35006 -1;38193 -1;37151 -1;38767 -1;38804 -1;38847 -1;39000 -1;39091 -1;39313 -1;3940\
    4 -1;39664 -1;39769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08689 B10368.141;18157 B10368.174;19555 B10368.143;20073 B10368.175;20957 B10368.145;24802 B10\
    368.176;26778 B10368.147;28202 B10368.177;30780 B10368.149;26547 B10368.178;27018 B10368.207;3\
    0896 B10368.179;31024 B10368.153;34865 B10368.180;36820 B10368.155;37877 B10368.181;37930 B103\
    68.157;27646 B10368.182;32278 B10368.159;29767 B10368.183;33241 B10368.161;35006 B10368.184;38\
    193 B10368.163;37151 B10368.185;38767 B10368.165;38804 B10368.186;38847 B10368.167;39000 B1036\
    8.187;39091 B10368.169;39313 B10368.188;39404 B10368.171;39664 B10368.189;39769 B10368.173"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1149895) 67108864, degreeTerms% "08684 1;0\
    8688 -1;18545 -1;19613 -1;20073 -1;20957 -1;26435 -1;26847 -1;28202 -1;30780 -1;26727 -1;2\
    7061 -1;30896 -1;31024 -1;36786 -1;36871 -1;37877 -1;37930 -1;28513 -1;32681 -1;29767 -1;3\
    3241 -1;37062 -1;38730 -1;37151 -1;38767 -1;38885 -1;38928 -1;39000 -1;39091 -1;39482 -1;3\
    9573 -1;39664 -1;39769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08688 B10368.141;18545 B10368.190;19613 B10368.144;20073 B10368.175;20957 B10368.145;26435 B10\
    368.191;26847 B10368.148;28202 B10368.177;30780 B10368.149;26727 B10368.192;27061 B10368.152;3\
    0896 B10368.179;31024 B10368.153;36786 B10368.193;36871 B10368.156;37877 B10368.181;37930 B103\
    68.157;28513 B10368.194;32681 B10368.160;29767 B10368.183;33241 B10368.161;37062 B10368.195;38\
    730 B10368.164;37151 B10368.185;38767 B10368.165;38885 B10368.196;38928 B10368.168;39000 B1036\
    8.187;39091 B10368.169;39482 B10368.197;39573 B10368.172;39664 B10368.189;39769 B10368.173"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-206661) 33554432, degreeTerms% "08684 1;08\
    687 -1;21870 -1;22767 -1;24802 -1;26778 -1;26435 -1;26847 -1;28202 -1;30780 -1;28151 -1;30\
    533 -1;34865 -1;36820 -1;36786 -1;36871 -1;37877 -1;37930 -1;32218 -1;38158 -1;35006 -1;38\
    193 -1;37062 -1;38730 -1;37151 -1;38767 -1;39157 -1;39235 -1;39313 -1;39404 -1;39482 -1;39\
    573 -1;39664 -1;39769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08687 B10368.141;21870 B10368.198;22767 B10368.146;24802 B10368.176;26778 B10368.147;26435 B10\
    368.191;26847 B10368.148;28202 B10368.177;30780 B10368.149;28151 B10368.199;30533 B10368.154;3\
    4865 B10368.180;36820 B10368.155;36786 B10368.193;36871 B10368.156;37877 B10368.181;37930 B103\
    68.157;32218 B10368.200;38158 B10368.162;35006 B10368.184;38193 B10368.163;37062 B10368.195;38\
    730 B10368.164;37151 B10368.185;38767 B10368.165;39157 B10368.201;39235 B10368.170;39313 B1036\
    8.188;39404 B10368.171;39482 B10368.197;39573 B10368.172;39664 B10368.189;39769 B10368.173"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-302221) 33554432, degreeTerms% "08684 1;08\
    686 -1;22529 -1;22963 -1;26547 -1;27018 -1;26727 -1;27061 -1;30896 -1;31024 -1;28151 -1;30\
    533 -1;34865 -1;36820 -1;36786 -1;36871 -1;37877 -1;37930 -1;38263 -1;38305 -1;38804 -1;38\
    847 -1;38885 -1;38928 -1;39000 -1;39091 -1;39157 -1;39235 -1;39313 -1;39404 -1;39482 -1;39\
    573 -1;39664 -1;39769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08686 B10368.141;22529 B10368.202;22963 B10368.150;26547 B10368.178;27018 B10368.207;26727 B10\
    368.192;27061 B10368.152;30896 B10368.179;31024 B10368.153;28151 B10368.199;30533 B10368.154;3\
    4865 B10368.180;36820 B10368.155;36786 B10368.193;36871 B10368.156;37877 B10368.181;37930 B103\
    68.157;38263 B10368.203;38305 B10368.166;38804 B10368.186;38847 B10368.167;38885 B10368.196;38\
    928 B10368.168;39000 B10368.187;39091 B10368.169;39157 B10368.201;39235 B10368.170;39313 B1036\
    8.188;39404 B10368.171;39482 B10368.197;39573 B10368.172;39664 B10368.189;39769 B10368.173"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1644091) 67108864, degreeTerms% "08684 1;0\
    8685 -1;26522 -1;32092 -1;27646 -1;32278 -1;28513 -1;32681 -1;29767 -1;33241 -1;32218 -1;3\
    8158 -1;35006 -1;38193 -1;37062 -1;38730 -1;37151 -1;38767 -1;38263 -1;38305 -1;38804 -1;3\
    8847 -1;38885 -1;38928 -1;39000 -1;39091 -1;39157 -1;39235 -1;39313 -1;39404 -1;39482 -1;3\
    9573 -1;39664 -1;39769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08685 B10368.141;26522 B10368.204;32092 B10368.158;27646 B10368.182;32278 B10368.159;28513 B10\
    368.194;32681 B10368.160;29767 B10368.183;33241 B10368.161;32218 B10368.200;38158 B10368.162;3\
    5006 B10368.184;38193 B10368.163;37062 B10368.195;38730 B10368.164;37151 B10368.185;38767 B103\
    68.165;38263 B10368.203;38305 B10368.166;38804 B10368.186;38847 B10368.167;38885 B10368.196;38\
    928 B10368.168;39000 B10368.187;39091 B10368.169;39157 B10368.201;39235 B10368.170;39313 B1036\
    8.188;39404 B10368.171;39482 B10368.197;39573 B10368.172;39664 B10368.189;39769 B10368.173"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02946 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-91009) 8388608, degreeTerms% "02946 1;0294\
    7 -1;08697 -1;10075 -1;10639 -1;11317 -1;12681 -1;13249 -1;13731 -1;14179 -1;13483 -1;1460\
    8 -1;14737 -1;14970 -1;14735 -1;14968 -1;15205 -1;15367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02947 B10368.109;08697 B10368.140;10075 B10368.130;12681 B10368.136;13249 B10368.131;10639 B10\
    368.139;11317 B10368.132;13731 B10368.137;14179 B10368.133;13483 B10368.118;14608 B10368.119;1\
    4735 B10368.120;14968 B10368.121;14737 B10368.122;14970 B10368.123;15205 B10368.124;15367 B103\
    68.125"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10416
end
end

/- ENReplay.Batches.Degree.B0163 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10432


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02946 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1707403) 67108864, degreeTerms% "02946 1;02955 \
    -1;05749 -1;10075 -1;07958 -1;11317 -1;07957 -1;13249 -1;10833 -1;14179 -1;10072 -1;14608 -1;1\
    3247 -1;14970 -1;11315 -1;14968 -1;14178 -1;15367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02955 B10368.109;05749 B10368.126;07957 B10368.127;07958 B10368.128;10833 B10368.129;10072 B10\
    368.111;11315 B10368.113;13247 B10368.115;14178 B10368.117;10075 B10368.130;13249 B10368.131;1\
    1317 B10368.132;14179 B10368.133;14608 B10368.119;14968 B10368.121;14970 B10368.123;15367 B103\
    68.125"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02946 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-22887) 1048576, degreeTerms% "02946 1;02950 -1;\
    06623 -1;10639 -1;07958 -1;11317 -1;10255 -1;13731 -1;10833 -1;14179 -1;12679 -1;14737 -1;1324\
    7 -1;14970 -1;13730 -1;15205 -1;14178 -1;15367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02950 B10368.109;06623 B10368.138;07958 B10368.128;10255 B10368.135;10833 B10368.129;12679 B10\
    368.114;13247 B10368.115;13730 B10368.116;14178 B10368.117;10639 B10368.139;11317 B10368.132;1\
    3731 B10368.137;14179 B10368.133;14737 B10368.122;14970 B10368.123;15205 B10368.124;15367 B103\
    68.125"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02946 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1132625) 67108864, degreeTerms% "02946 1;02951 \
    -1;06622 -1;12681 -1;07957 -1;13249 -1;10255 -1;13731 -1;10833 -1;14179 -1;10636 -1;14735 -1;1\
    1315 -1;14968 -1;13730 -1;15205 -1;14178 -1;15367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02951 B10368.215;06622 B10368.134;07957 B10368.127;10255 B10368.135;10833 B10368.129;10636 B10\
    368.112;11315 B10368.113;13730 B10368.116;14178 B10368.117;12681 B10368.136;13249 B10368.131;1\
    3731 B10368.137;14179 B10368.133;14735 B10368.120;14968 B10368.121;15205 B10368.124;15367 B103\
    68.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02946 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-238791) 33554432, degreeTerms% "02946 1;02948 -\
    1;08693 -1;13483 -1;10072 -1;14608 -1;12679 -1;14737 -1;13247 -1;14970 -1;10636 -1;14735 -1;11\
    315 -1;14968 -1;13730 -1;15205 -1;14178 -1;15367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02948 B10368.215;08693 B10368.110;10072 B10368.111;10636 B10368.112;11315 B10368.113;12679 B10\
    368.114;13247 B10368.115;13730 B10368.116;14178 B10368.117;13483 B10368.118;14608 B10368.119;1\
    4735 B10368.120;14968 B10368.121;14737 B10368.122;14970 B10368.123;15205 B10368.124;15367 B103\
    68.125"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (141511) 16777216, degreeTerms% "08691 1;0869\
    7 -1;17791 -1;19556 -1;19614 -1;20958 -1;22771 -1;26780 -1;26848 -1;30781 -1;22959 -1;2701\
    7 -1;27060 -1;31023 -1;30536 -1;36821 -1;36872 -1;37931 -1;32093 -1;32279 -1;32682 -1;3324\
    2 -1;38159 -1;38194 -1;38731 -1;38768 -1;38304 -1;38846 -1;38927 -1;39092 -1;39236 -1;3940\
    5 -1;39574 -1;39770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08697 B10368.141;17791 B10368.142;19556 B10368.143;19614 B10368.144;20958 B10368.145;22771 B10\
    368.146;26780 B10368.147;26848 B10368.148;30781 B10368.149;22959 B10368.150;27017 B10368.207;2\
    7060 B10368.152;31023 B10368.153;30536 B10368.154;36821 B10368.155;36872 B10368.156;37931 B103\
    68.157;32093 B10368.158;32279 B10368.159;32682 B10368.160;33242 B10368.161;38159 B10368.162;38\
    194 B10368.163;38731 B10368.164;38768 B10368.165;38304 B10368.166;38846 B10368.167;38927 B1036\
    8.168;39092 B10368.169;39236 B10368.170;39405 B10368.171;39574 B10368.172;39770 B10368.173"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-214489) 33554432, degreeTerms% "08691 1;08696 -\
    1;18158 -1;19556 -1;20074 -1;20958 -1;24813 -1;26780 -1;28204 -1;30781 -1;26545 -1;27017 -1;30\
    895 -1;31023 -1;34872 -1;36821 -1;37878 -1;37931 -1;27648 -1;32279 -1;29768 -1;33242 -1;35019 \
    -1;38194 -1;37152 -1;38768 -1;38803 -1;38846 -1;39001 -1;39092 -1;39314 -1;39405 -1;39665 -1;3\
    9770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08696 B10368.141;18158 B10368.174;19556 B10368.143;20074 B10368.175;20958 B10368.145;24813 B10\
    368.176;26780 B10368.147;28204 B10368.177;30781 B10368.149;26545 B10368.178;27017 B10368.207;3\
    0895 B10368.179;31023 B10368.153;34872 B10368.180;36821 B10368.155;37878 B10368.181;37931 B103\
    68.157;27648 B10368.182;32279 B10368.159;29768 B10368.183;33242 B10368.161;35019 B10368.184;38\
    194 B10368.163;37152 B10368.185;38768 B10368.165;38803 B10368.186;38846 B10368.167;39001 B1036\
    8.187;39092 B10368.169;39314 B10368.188;39405 B10368.171;39665 B10368.189;39770 B10368.173"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-361099) 33554432, degreeTerms% "08691 1;08695 -\
    1;18546 -1;19614 -1;20074 -1;20958 -1;26436 -1;26848 -1;28204 -1;30781 -1;26725 -1;27060 -1;30\
    895 -1;31023 -1;36787 -1;36872 -1;37878 -1;37931 -1;28514 -1;32682 -1;29768 -1;33242 -1;37063 \
    -1;38731 -1;37152 -1;38768 -1;38884 -1;38927 -1;39001 -1;39092 -1;39483 -1;39574 -1;39665 -1;3\
    9770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08695 B10368.141;18546 B10368.190;19614 B10368.144;20074 B10368.175;20958 B10368.145;26436 B10\
    368.191;26848 B10368.148;28204 B10368.177;30781 B10368.149;26725 B10368.192;27060 B10368.152;3\
    0895 B10368.179;31023 B10368.153;36787 B10368.193;36872 B10368.156;37878 B10368.181;37931 B103\
    68.157;28514 B10368.194;32682 B10368.160;29768 B10368.183;33242 B10368.161;37063 B10368.195;38\
    731 B10368.164;37152 B10368.185;38768 B10368.165;38884 B10368.196;38927 B10368.168;39001 B1036\
    8.187;39092 B10368.169;39483 B10368.197;39574 B10368.172;39665 B10368.189;39770 B10368.173"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (311019) 67108864, degreeTerms% "08691 1;0869\
    4 -1;21891 -1;22771 -1;24813 -1;26780 -1;26436 -1;26848 -1;28204 -1;30781 -1;28172 -1;3053\
    6 -1;34872 -1;36821 -1;36787 -1;36872 -1;37878 -1;37931 -1;32260 -1;38159 -1;35019 -1;3819\
    4 -1;37063 -1;38731 -1;37152 -1;38768 -1;39158 -1;39236 -1;39314 -1;39405 -1;39483 -1;3957\
    4 -1;39665 -1;39770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08694 B10368.141;21891 B10368.198;22771 B10368.146;24813 B10368.176;26780 B10368.147;26436 B10\
    368.191;26848 B10368.148;28204 B10368.177;30781 B10368.149;28172 B10368.199;30536 B10368.154;3\
    4872 B10368.180;36821 B10368.155;36787 B10368.193;36872 B10368.156;37878 B10368.181;37931 B103\
    68.157;32260 B10368.200;38159 B10368.162;35019 B10368.184;38194 B10368.163;37063 B10368.195;38\
    731 B10368.164;37152 B10368.185;38768 B10368.165;39158 B10368.201;39236 B10368.170;39314 B1036\
    8.188;39405 B10368.171;39483 B10368.197;39574 B10368.172;39665 B10368.189;39770 B10368.173"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (343719) 67108864, degreeTerms% "08691 1;0869\
    3 -1;22525 -1;22959 -1;26545 -1;27017 -1;26725 -1;27060 -1;30895 -1;31023 -1;28172 -1;3053\
    6 -1;34872 -1;36821 -1;36787 -1;36872 -1;37878 -1;37931 -1;38262 -1;38304 -1;38803 -1;3884\
    6 -1;38884 -1;38927 -1;39001 -1;39092 -1;39158 -1;39236 -1;39314 -1;39405 -1;39483 -1;3957\
    4 -1;39665 -1;39770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08693 B10368.141;22525 B10368.202;22959 B10368.150;26545 B10368.178;27017 B10368.207;26725 B10\
    368.192;27060 B10368.152;30895 B10368.179;31023 B10368.153;28172 B10368.199;30536 B10368.154;3\
    4872 B10368.180;36821 B10368.155;36787 B10368.193;36872 B10368.156;37878 B10368.181;37931 B103\
    68.157;38262 B10368.216;38304 B10368.166;38803 B10368.186;38846 B10368.167;38884 B10368.196;38\
    927 B10368.168;39001 B10368.187;39092 B10368.169;39158 B10368.201;39236 B10368.170;39314 B1036\
    8.188;39405 B10368.171;39483 B10368.197;39574 B10368.172;39665 B10368.189;39770 B10368.173"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (405409) 33554432, degreeTerms% "08691 1;0869\
    2 -1;26528 -1;32093 -1;27648 -1;32279 -1;28514 -1;32682 -1;29768 -1;33242 -1;32260 -1;3815\
    9 -1;35019 -1;38194 -1;37063 -1;38731 -1;37152 -1;38768 -1;38262 -1;38304 -1;38803 -1;3884\
    6 -1;38884 -1;38927 -1;39001 -1;39092 -1;39158 -1;39236 -1;39314 -1;39405 -1;39483 -1;3957\
    4 -1;39665 -1;39770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08692 B10368.141;26528 B10368.204;32093 B10368.158;27648 B10368.182;32279 B10368.159;28514 B10\
    368.194;32682 B10368.160;29768 B10368.183;33242 B10368.161;32260 B10368.200;38159 B10368.162;3\
    5019 B10368.184;38194 B10368.163;37063 B10368.195;38731 B10368.164;37152 B10368.185;38768 B103\
    68.165;38262 B10368.216;38304 B10368.166;38803 B10368.186;38846 B10368.167;38884 B10368.196;38\
    927 B10368.168;39001 B10368.187;39092 B10368.169;39158 B10368.201;39236 B10368.170;39314 B1036\
    8.188;39405 B10368.171;39483 B10368.197;39574 B10368.172;39665 B10368.189;39770 B10368.173"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02961 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-941385) 33554432, degreeTerms% "02961 1;02963 \
    -1;08704 -1;10103 -1;10499 -1;11324 -1;12687 -1;13256 -1;13690 -1;14185 -1;13518 -1;14632 -1;1\
    4748 -1;14984 -1;14834 -1;15027 -1;15221 -1;15383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02963 B10368.109;08704 B10368.110;10103 B10368.111;10499 B10368.112;11324 B10368.113;12687 B10\
    368.114;13256 B10368.115;13690 B10368.217;14185 B10368.117;13518 B10368.118;14632 B10368.218;1\
    4748 B10368.120;14984 B10368.121;14834 B10368.122;15027 B10368.123;15221 B10368.124;15383 B103\
    68.125"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02961 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1612871) 33554432, degreeTerms% "02961 1;0\
    2975 -1;05762 -1;10103 -1;07964 -1;11324 -1;07996 -1;13256 -1;10839 -1;14185 -1;10166 -1;1\
    4632 -1;13295 -1;14984 -1;11402 -1;15027 -1;14216 -1;15383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02975 B10368.109;05762 B10368.126;07964 B10368.127;07996 B10368.128;10839 B10368.129;10103 B10\
    368.111;11324 B10368.113;13256 B10368.115;14185 B10368.117;10166 B10368.130;13295 B10368.131;1\
    1402 B10368.132;14216 B10368.133;14632 B10368.218;14984 B10368.121;15027 B10368.123;15383 B103\
    68.125"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02961 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-118565) 33554432, degreeTerms% "02961 1;02970 \
    -1;06490 -1;10499 -1;07964 -1;11324 -1;10243 -1;13690 -1;10839 -1;14185 -1;12698 -1;14748 -1;1\
    3295 -1;14984 -1;13695 -1;15221 -1;14216 -1;15383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02970 B10368.109;06490 B10368.134;07964 B10368.127;10243 B10368.219;10839 B10368.129;10499 B10\
    368.112;11324 B10368.113;13690 B10368.217;14185 B10368.117;12698 B10368.220;13295 B10368.131;1\
    3695 B10368.221;14216 B10368.133;14748 B10368.120;14984 B10368.121;15221 B10368.124;15383 B103\
    68.125"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02961 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-37027) 8388608, degreeTerms% "02961 1;0296\
    6 -1;06496 -1;12687 -1;07996 -1;13256 -1;10243 -1;13690 -1;10839 -1;14185 -1;10510 -1;1483\
    4 -1;11402 -1;15027 -1;13695 -1;15221 -1;14216 -1;15383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02966 B10368.109;06496 B10368.138;07996 B10368.128;10243 B10368.219;10839 B10368.129;12687 B10\
    368.114;13256 B10368.115;13690 B10368.217;14185 B10368.117;10510 B10368.139;11402 B10368.132;1\
    3695 B10368.221;14216 B10368.133;14834 B10368.122;15027 B10368.123;15221 B10368.124;15383 B103\
    68.125"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02961 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-4860259) 67108864, degreeTerms% "02961 1;0\
    2962 -1;08875 -1;13518 -1;10166 -1;14632 -1;12698 -1;14748 -1;13295 -1;14984 -1;10510 -1;1\
    4834 -1;11402 -1;15027 -1;13695 -1;15221 -1;14216 -1;15383 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02962 B10368.109;08875 B10368.140;10166 B10368.130;12698 B10368.220;13295 B10368.131;10510 B10\
    368.139;11402 B10368.132;13695 B10368.221;14216 B10368.133;13518 B10368.118;14632 B10368.218;1\
    4748 B10368.120;14984 B10368.121;14834 B10368.122;15027 B10368.123;15221 B10368.124;15383 B103\
    68.125"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1163109) 67108864, degreeTerms% "08698 1;0\
    8704 -1;17792 -1;19558 -1;19610 -1;20959 -1;22768 -1;26781 -1;26844 -1;30782 -1;22964 -1;2\
    7020 -1;27059 -1;31027 -1;30534 -1;36823 -1;36869 -1;37935 -1;32094 -1;32280 -1;32665 -1;3\
    3244 -1;38160 -1;38195 -1;38733 -1;38770 -1;38307 -1;38849 -1;38926 -1;39093 -1;39237 -1;3\
    9406 -1;39575 -1;39771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08704 B10368.141;17792 B10368.142;19558 B10368.143;19610 B10368.144;20959 B10368.145;22768 B10\
    368.146;26781 B10368.147;26844 B10368.148;30782 B10368.149;22964 B10368.150;27020 B10368.151;2\
    7059 B10368.152;31027 B10368.153;30534 B10368.154;36823 B10368.155;36869 B10368.156;37935 B103\
    68.157;32094 B10368.158;32280 B10368.159;32665 B10368.160;33244 B10368.161;38160 B10368.162;38\
    195 B10368.163;38733 B10368.164;38770 B10368.165;38307 B10368.166;38849 B10368.167;38926 B1036\
    8.168;39093 B10368.169;39237 B10368.170;39406 B10368.171;39575 B10368.172;39771 B10368.173"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10448


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1962929) 33554432, degreeTerms% "08698 1;08\
    703 -1;18162 -1;19558 -1;20075 -1;20959 -1;24816 -1;26781 -1;28205 -1;30782 -1;26551 -1;27\
    020 -1;30898 -1;31027 -1;34881 -1;36823 -1;37880 -1;37935 -1;27649 -1;32280 -1;29770 -1;33\
    244 -1;35026 -1;38195 -1;37154 -1;38770 -1;38806 -1;38849 -1;39002 -1;39093 -1;39315 -1;39\
    406 -1;39666 -1;39771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08703 B10368.141;18162 B10368.174;19558 B10368.143;20075 B10368.175;20959 B10368.145;24816 B10\
    368.176;26781 B10368.147;28205 B10368.177;30782 B10368.149;26551 B10368.178;27020 B10368.151;3\
    0898 B10368.179;31027 B10368.153;34881 B10368.180;36823 B10368.155;37880 B10368.181;37935 B103\
    68.157;27649 B10368.182;32280 B10368.159;29770 B10368.183;33244 B10368.161;35026 B10368.184;38\
    195 B10368.163;37154 B10368.185;38770 B10368.165;38806 B10368.186;38849 B10368.167;39002 B1036\
    8.187;39093 B10368.169;39315 B10368.188;39406 B10368.171;39666 B10368.189;39771 B10368.173"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-413639) 33554432, degreeTerms% "08698 1;08702 -\
    1;18524 -1;19610 -1;20075 -1;20959 -1;26432 -1;26844 -1;28205 -1;30782 -1;26723 -1;27059 -1;30\
    898 -1;31027 -1;36784 -1;36869 -1;37880 -1;37935 -1;28491 -1;32665 -1;29770 -1;33244 -1;37065 \
    -1;38733 -1;37154 -1;38770 -1;38883 -1;38926 -1;39002 -1;39093 -1;39484 -1;39575 -1;39666 -1;3\
    9771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08702 B10368.141;18524 B10368.190;19610 B10368.144;20075 B10368.175;20959 B10368.145;26432 B10\
    368.191;26844 B10368.148;28205 B10368.177;30782 B10368.149;26723 B10368.192;27059 B10368.152;3\
    0898 B10368.179;31027 B10368.153;36784 B10368.193;36869 B10368.156;37880 B10368.181;37935 B103\
    68.157;28491 B10368.194;32665 B10368.160;29770 B10368.183;33244 B10368.161;37065 B10368.195;38\
    733 B10368.164;37154 B10368.185;38770 B10368.165;38883 B10368.196;38926 B10368.168;39002 B1036\
    8.187;39093 B10368.169;39484 B10368.197;39575 B10368.172;39666 B10368.189;39771 B10368.173"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-757905) 8388608, degreeTerms% "08698 1;0870\
    1 -1;21877 -1;22768 -1;24816 -1;26781 -1;26432 -1;26844 -1;28205 -1;30782 -1;28159 -1;3053\
    4 -1;34881 -1;36823 -1;36784 -1;36869 -1;37880 -1;37935 -1;32227 -1;38160 -1;35026 -1;3819\
    5 -1;37065 -1;38733 -1;37154 -1;38770 -1;39159 -1;39237 -1;39315 -1;39406 -1;39484 -1;3957\
    5 -1;39666 -1;39771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08701 B10368.141;21877 B10368.198;22768 B10368.146;24816 B10368.176;26781 B10368.147;26432 B10\
    368.191;26844 B10368.148;28205 B10368.177;30782 B10368.149;28159 B10368.199;30534 B10368.154;3\
    4881 B10368.180;36823 B10368.155;36784 B10368.193;36869 B10368.156;37880 B10368.181;37935 B103\
    68.157;32227 B10368.200;38160 B10368.162;35026 B10368.184;38195 B10368.163;37065 B10368.195;38\
    733 B10368.164;37154 B10368.185;38770 B10368.165;39159 B10368.201;39237 B10368.170;39315 B1036\
    8.188;39406 B10368.171;39484 B10368.197;39575 B10368.172;39666 B10368.189;39771 B10368.173"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3426177) 67108864, degreeTerms% "08698 1;08\
    700 -1;22530 -1;22964 -1;26551 -1;27020 -1;26723 -1;27059 -1;30898 -1;31027 -1;28159 -1;30\
    534 -1;34881 -1;36823 -1;36784 -1;36869 -1;37880 -1;37935 -1;38265 -1;38307 -1;38806 -1;38\
    849 -1;38883 -1;38926 -1;39002 -1;39093 -1;39159 -1;39237 -1;39315 -1;39406 -1;39484 -1;39\
    575 -1;39666 -1;39771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08700 B10368.141;22530 B10368.202;22964 B10368.150;26551 B10368.178;27020 B10368.151;26723 B10\
    368.192;27059 B10368.152;30898 B10368.179;31027 B10368.153;28159 B10368.199;30534 B10368.154;3\
    4881 B10368.180;36823 B10368.155;36784 B10368.193;36869 B10368.156;37880 B10368.181;37935 B103\
    68.157;38265 B10368.203;38307 B10368.166;38806 B10368.186;38849 B10368.167;38883 B10368.196;38\
    926 B10368.168;39002 B10368.187;39093 B10368.169;39159 B10368.201;39237 B10368.170;39315 B1036\
    8.188;39406 B10368.171;39484 B10368.197;39575 B10368.172;39666 B10368.189;39771 B10368.173"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1590249) 16777216, degreeTerms% "08698 1;08\
    699 -1;26529 -1;32094 -1;27649 -1;32280 -1;28491 -1;32665 -1;29770 -1;33244 -1;32227 -1;38\
    160 -1;35026 -1;38195 -1;37065 -1;38733 -1;37154 -1;38770 -1;38265 -1;38307 -1;38806 -1;38\
    849 -1;38883 -1;38926 -1;39002 -1;39093 -1;39159 -1;39237 -1;39315 -1;39406 -1;39484 -1;39\
    575 -1;39666 -1;39771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08699 B10368.141;26529 B10368.204;32094 B10368.158;27649 B10368.182;32280 B10368.159;28491 B10\
    368.194;32665 B10368.160;29770 B10368.183;33244 B10368.161;32227 B10368.200;38160 B10368.162;3\
    5026 B10368.184;38195 B10368.163;37065 B10368.195;38733 B10368.164;37154 B10368.185;38770 B103\
    68.165;38265 B10368.203;38307 B10368.166;38806 B10368.186;38849 B10368.167;38883 B10368.196;38\
    926 B10368.168;39002 B10368.187;39093 B10368.169;39159 B10368.201;39237 B10368.170;39315 B1036\
    8.188;39406 B10368.171;39484 B10368.197;39575 B10368.172;39666 B10368.189;39771 B10368.173"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02982 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-4251443) 67108864, degreeTerms% "02982 1;02984 \
    -1;08711 -1;10110 -1;10590 -1;11330 -1;12692 -1;13263 -1;13743 -1;14192 -1;13490 -1;14625 -1;1\
    4755 -1;14991 -1;14852 -1;15041 -1;15228 -1;15390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02984 B10368.109;08711 B10368.110;10110 B10368.111;10590 B10368.112;11330 B10368.113;12692 B10\
    368.114;13263 B10368.115;13743 B10368.116;14192 B10368.117;13490 B10368.118;14625 B10368.119;1\
    4755 B10368.120;14991 B10368.121;14852 B10368.122;15041 B10368.123;15228 B10368.124;15390 B103\
    68.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02982 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3278301) 33554432, degreeTerms% "02982 1;02996 \
    -1;05769 -1;10110 -1;07971 -1;11330 -1;08017 -1;13263 -1;10853 -1;14192 -1;10152 -1;14625 -1;1\
    3307 -1;14991 -1;11415 -1;15041 -1;14235 -1;15390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02996 B10368.109;05769 B10368.126;07971 B10368.127;08017 B10368.128;10853 B10368.129;10110 B10\
    368.111;11330 B10368.113;13263 B10368.115;14192 B10368.117;10152 B10368.130;13307 B10368.131;1\
    1415 B10368.132;14235 B10368.133;14625 B10368.119;14991 B10368.121;15041 B10368.123;15390 B103\
    68.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02982 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-990745) 33554432, degreeTerms% "02982 1;02991 -\
    1;06532 -1;10590 -1;07971 -1;11330 -1;10266 -1;13743 -1;10853 -1;14192 -1;12634 -1;14755 -1;13\
    307 -1;14991 -1;13789 -1;15228 -1;14235 -1;15390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02991 B10368.109;06532 B10368.134;07971 B10368.127;10266 B10368.135;10853 B10368.129;10590 B10\
    368.112;11330 B10368.113;13743 B10368.116;14192 B10368.117;12634 B10368.220;13307 B10368.131;1\
    3789 B10368.137;14235 B10368.133;14755 B10368.120;14991 B10368.121;15228 B10368.124;15390 B103\
    68.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02982 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2667323) 67108864, degreeTerms% "02982 1;02987 \
    -1;06643 -1;12692 -1;08017 -1;13263 -1;10266 -1;13743 -1;10853 -1;14192 -1;10692 -1;14852 -1;1\
    1415 -1;15041 -1;13789 -1;15228 -1;14235 -1;15390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02987 B10368.109;06643 B10368.138;08017 B10368.128;10266 B10368.135;10853 B10368.129;12692 B10\
    368.114;13263 B10368.115;13743 B10368.116;14192 B10368.117;10692 B10368.139;11415 B10368.132;1\
    3789 B10368.137;14235 B10368.133;14852 B10368.122;15041 B10368.123;15228 B10368.124;15390 B103\
    68.125"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02982 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-868285) 33554432, degreeTerms% "02982 1;02983 -\
    1;08742 -1;13490 -1;10152 -1;14625 -1;12634 -1;14755 -1;13307 -1;14991 -1;10692 -1;14852 -1;11\
    415 -1;15041 -1;13789 -1;15228 -1;14235 -1;15390 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02983 B10368.109;08742 B10368.140;10152 B10368.130;12634 B10368.220;13307 B10368.131;10692 B10\
    368.139;11415 B10368.132;13789 B10368.137;14235 B10368.133;13490 B10368.118;14625 B10368.119;1\
    4755 B10368.120;14991 B10368.121;14852 B10368.122;15041 B10368.123;15228 B10368.124;15390 B103\
    68.125"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2358549) 67108864, degreeTerms% "08705 1;0\
    8711 -1;17793 -1;19559 -1;19611 -1;20960 -1;22772 -1;26782 -1;26846 -1;30783 -1;22960 -1;2\
    7019 -1;27057 -1;31026 -1;30537 -1;36824 -1;36870 -1;37936 -1;32095 -1;32281 -1;32673 -1;3\
    3245 -1;38161 -1;38196 -1;38734 -1;38771 -1;38306 -1;38848 -1;38925 -1;39094 -1;39238 -1;3\
    9407 -1;39576 -1;39772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08711 B10368.141;17793 B10368.142;19559 B10368.143;19611 B10368.144;20960 B10368.145;22772 B10\
    368.146;26782 B10368.147;26846 B10368.148;30783 B10368.149;22960 B10368.150;27019 B10368.151;2\
    7057 B10368.152;31026 B10368.153;30537 B10368.154;36824 B10368.155;36870 B10368.156;37936 B103\
    68.157;32095 B10368.158;32281 B10368.159;32673 B10368.160;33245 B10368.161;38161 B10368.162;38\
    196 B10368.163;38734 B10368.164;38771 B10368.165;38306 B10368.166;38848 B10368.167;38925 B1036\
    8.168;39094 B10368.169;39238 B10368.170;39407 B10368.171;39576 B10368.172;39772 B10368.173"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (703843) 67108864, degreeTerms% "08705 1;08710 -\
    1;18163 -1;19559 -1;20076 -1;20960 -1;24819 -1;26782 -1;28207 -1;30783 -1;26549 -1;27019 -1;30\
    897 -1;31026 -1;34882 -1;36824 -1;37881 -1;37936 -1;27650 -1;32281 -1;29771 -1;33245 -1;35031 \
    -1;38196 -1;37155 -1;38771 -1;38805 -1;38848 -1;39003 -1;39094 -1;39316 -1;39407 -1;39667 -1;3\
    9772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08710 B10368.141;18163 B10368.174;19559 B10368.143;20076 B10368.175;20960 B10368.145;24819 B10\
    368.176;26782 B10368.147;28207 B10368.177;30783 B10368.149;26549 B10368.178;27019 B10368.151;3\
    0897 B10368.179;31026 B10368.153;34882 B10368.180;36824 B10368.155;37881 B10368.181;37936 B103\
    68.157;27650 B10368.182;32281 B10368.159;29771 B10368.183;33245 B10368.161;35031 B10368.184;38\
    196 B10368.163;37155 B10368.185;38771 B10368.165;38805 B10368.186;38848 B10368.167;39003 B1036\
    8.187;39094 B10368.169;39316 B10368.188;39407 B10368.171;39667 B10368.189;39772 B10368.173"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-187885) 8388608, degreeTerms% "08705 1;08709 -\
    1;18531 -1;19611 -1;20076 -1;20960 -1;26434 -1;26846 -1;28207 -1;30783 -1;26721 -1;27057 -1;30\
    897 -1;31026 -1;36785 -1;36870 -1;37881 -1;37936 -1;28506 -1;32673 -1;29771 -1;33245 -1;37066 \
    -1;38734 -1;37155 -1;38771 -1;38882 -1;38925 -1;39003 -1;39094 -1;39485 -1;39576 -1;39667 -1;3\
    9772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08709 B10368.141;18531 B10368.190;19611 B10368.144;20076 B10368.175;20960 B10368.145;26434 B10\
    368.191;26846 B10368.148;28207 B10368.177;30783 B10368.149;26721 B10368.192;27057 B10368.152;3\
    0897 B10368.179;31026 B10368.153;36785 B10368.193;36870 B10368.156;37881 B10368.181;37936 B103\
    68.157;28506 B10368.194;32673 B10368.160;29771 B10368.183;33245 B10368.161;37066 B10368.195;38\
    734 B10368.164;37155 B10368.185;38771 B10368.165;38882 B10368.196;38925 B10368.168;39003 B1036\
    8.187;39094 B10368.169;39485 B10368.197;39576 B10368.172;39667 B10368.189;39772 B10368.173"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-70571) 8388608, degreeTerms% "08705 1;0870\
    8 -1;21892 -1;22772 -1;24819 -1;26782 -1;26434 -1;26846 -1;28207 -1;30783 -1;28177 -1;3053\
    7 -1;34882 -1;36824 -1;36785 -1;36870 -1;37881 -1;37936 -1;32263 -1;38161 -1;35031 -1;3819\
    6 -1;37066 -1;38734 -1;37155 -1;38771 -1;39160 -1;39238 -1;39316 -1;39407 -1;39485 -1;3957\
    6 -1;39667 -1;39772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08708 B10368.141;21892 B10368.198;22772 B10368.146;24819 B10368.176;26782 B10368.147;26434 B10\
    368.191;26846 B10368.148;28207 B10368.177;30783 B10368.149;28177 B10368.199;30537 B10368.154;3\
    4882 B10368.180;36824 B10368.155;36785 B10368.193;36870 B10368.156;37881 B10368.181;37936 B103\
    68.157;32263 B10368.200;38161 B10368.162;35031 B10368.184;38196 B10368.163;37066 B10368.195;38\
    734 B10368.164;37155 B10368.185;38771 B10368.165;39160 B10368.201;39238 B10368.170;39316 B1036\
    8.188;39407 B10368.171;39485 B10368.197;39576 B10368.172;39667 B10368.189;39772 B10368.173"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-101015) 33554432, degreeTerms% "08705 1;08\
    707 -1;22526 -1;22960 -1;26549 -1;27019 -1;26721 -1;27057 -1;30897 -1;31026 -1;28177 -1;30\
    537 -1;34882 -1;36824 -1;36785 -1;36870 -1;37881 -1;37936 -1;38264 -1;38306 -1;38805 -1;38\
    848 -1;38882 -1;38925 -1;39003 -1;39094 -1;39160 -1;39238 -1;39316 -1;39407 -1;39485 -1;39\
    576 -1;39667 -1;39772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08707 B10368.141;22526 B10368.202;22960 B10368.150;26549 B10368.178;27019 B10368.151;26721 B10\
    368.192;27057 B10368.152;30897 B10368.179;31026 B10368.153;28177 B10368.199;30537 B10368.154;3\
    4882 B10368.180;36824 B10368.155;36785 B10368.193;36870 B10368.156;37881 B10368.181;37936 B103\
    68.157;38264 B10368.203;38306 B10368.166;38805 B10368.186;38848 B10368.167;38882 B10368.196;38\
    925 B10368.168;39003 B10368.187;39094 B10368.169;39160 B10368.201;39238 B10368.170;39316 B1036\
    8.188;39407 B10368.171;39485 B10368.197;39576 B10368.172;39667 B10368.189;39772 B10368.173"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1128329) 67108864, degreeTerms% "08705 1;08\
    706 -1;26530 -1;32095 -1;27650 -1;32281 -1;28506 -1;32673 -1;29771 -1;33245 -1;32263 -1;38\
    161 -1;35031 -1;38196 -1;37066 -1;38734 -1;37155 -1;38771 -1;38264 -1;38306 -1;38805 -1;38\
    848 -1;38882 -1;38925 -1;39003 -1;39094 -1;39160 -1;39238 -1;39316 -1;39407 -1;39485 -1;39\
    576 -1;39667 -1;39772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08706 B10368.141;26530 B10368.204;32095 B10368.158;27650 B10368.182;32281 B10368.159;28506 B10\
    368.194;32673 B10368.160;29771 B10368.183;33245 B10368.161;32263 B10368.200;38161 B10368.162;3\
    5031 B10368.184;38196 B10368.163;37066 B10368.195;38734 B10368.164;37155 B10368.185;38771 B103\
    68.165;38264 B10368.203;38306 B10368.166;38805 B10368.186;38848 B10368.167;38882 B10368.196;38\
    925 B10368.168;39003 B10368.187;39094 B10368.169;39160 B10368.201;39238 B10368.170;39316 B1036\
    8.188;39407 B10368.171;39485 B10368.197;39576 B10368.172;39667 B10368.189;39772 B10368.173"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10464


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03056 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-100795) 8388608, degreeTerms% "03056 1;0305\
    7 -1;08718 -1;10183 -1;10709 -1;11472 -1;12591 -1;13366 -1;13805 -1;14316 -1;13525 -1;1463\
    6 -1;14873 -1;15123 -1;14782 -1;15103 -1;15251 -1;15413 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03057 B10368.109;08718 B10368.140;10183 B10368.130;12591 B10368.220;13366 B10368.131;10709 B10\
    368.139;11472 B10368.132;13805 B10368.221;14316 B10368.133;13525 B10368.214;14636 B10368.211;1\
    4782 B10368.222;15103 B10368.121;14873 B10368.206;15123 B10368.212;15251 B10368.124;15413 B103\
    68.125"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03056 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-507543) 33554432, degreeTerms% "03056 1;03071 -\
    1;05811 -1;10183 -1;08063 -1;11472 -1;08043 -1;13366 -1;10918 -1;14316 -1;10205 -1;14636 -1;13\
    345 -1;15123 -1;11456 -1;15103 -1;14283 -1;15413 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03071 B10368.109;05811 B10368.126;08043 B10368.127;08063 B10368.128;10918 B10368.129;10205 B10\
    368.210;11456 B10368.113;13345 B10368.115;14283 B10368.117;10183 B10368.130;13366 B10368.131;1\
    1472 B10368.132;14316 B10368.133;14636 B10368.211;15103 B10368.121;15123 B10368.212;15413 B103\
    68.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03056 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1464495) 67108864, degreeTerms% "03056 1;03062 \
    -1;06651 -1;10709 -1;08063 -1;11472 -1;10249 -1;13805 -1;10918 -1;14316 -1;12736 -1;14873 -1;1\
    3345 -1;15123 -1;13770 -1;15251 -1;14283 -1;15413 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03062 B10368.109;06651 B10368.138;08063 B10368.128;10249 B10368.219;10918 B10368.129;12736 B10\
    368.114;13345 B10368.115;13770 B10368.217;14283 B10368.117;10709 B10368.139;11472 B10368.132;1\
    3805 B10368.221;14316 B10368.133;14873 B10368.206;15123 B10368.212;15251 B10368.124;15413 B103\
    68.125"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03056 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-21683) 2097152, degreeTerms% "03056 1;03066 -1;\
    06510 -1;12591 -1;08043 -1;13366 -1;10249 -1;13805 -1;10918 -1;14316 -1;10580 -1;14782 -1;1145\
    6 -1;15103 -1;13770 -1;15251 -1;14283 -1;15413 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03066 B10368.109;06510 B10368.134;08043 B10368.127;10249 B10368.219;10918 B10368.129;10580 B10\
    368.112;11456 B10368.113;13770 B10368.217;14283 B10368.117;12591 B10368.220;13366 B10368.131;1\
    3805 B10368.221;14316 B10368.133;14782 B10368.222;15103 B10368.121;15251 B10368.124;15413 B103\
    68.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03056 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-264511) 16777216, degreeTerms% "03056 1;03059 -\
    1;08903 -1;13525 -1;10205 -1;14636 -1;12736 -1;14873 -1;13345 -1;15123 -1;10580 -1;14782 -1;11\
    456 -1;15103 -1;13770 -1;15251 -1;14283 -1;15413 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03059 B10368.109;08903 B10368.110;10205 B10368.210;10580 B10368.112;11456 B10368.113;12736 B10\
    368.114;13345 B10368.115;13770 B10368.217;14283 B10368.117;13525 B10368.214;14636 B10368.211;1\
    4782 B10368.222;15103 B10368.121;14873 B10368.206;15123 B10368.212;15251 B10368.124;15413 B103\
    68.125"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-281219) 16777216, degreeTerms% "08712 1;08718 -\
    1;17794 -1;19560 -1;19615 -1;20961 -1;22754 -1;26784 -1;26850 -1;30785 -1;22965 -1;27021 -1;27\
    073 -1;31040 -1;30519 -1;36825 -1;36875 -1;37937 -1;32125 -1;32328 -1;32705 -1;33302 -1;38162 \
    -1;38227 -1;38735 -1;38790 -1;38308 -1;38850 -1;38929 -1;39095 -1;39239 -1;39408 -1;39577 -1;3\
    9773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08718 B10368.141;17794 B10368.142;19560 B10368.143;19615 B10368.144;20961 B10368.145;22754 B10\
    368.146;26784 B10368.147;26850 B10368.148;30785 B10368.149;22965 B10368.150;27021 B10368.207;2\
    7073 B10368.152;31040 B10368.153;30519 B10368.154;36825 B10368.155;36875 B10368.156;37937 B103\
    68.157;32125 B10368.158;32328 B10368.159;32705 B10368.160;33302 B10368.161;38162 B10368.208;38\
    227 B10368.163;38735 B10368.209;38790 B10368.223;38308 B10368.166;38850 B10368.167;38929 B1036\
    8.168;39095 B10368.169;39239 B10368.170;39408 B10368.171;39577 B10368.172;39773 B10368.173"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-743849) 33554432, degreeTerms% "08712 1;08717 -\
    1;18190 -1;19560 -1;20100 -1;20961 -1;24841 -1;26784 -1;28250 -1;30785 -1;26552 -1;27021 -1;30\
    900 -1;31040 -1;34892 -1;36825 -1;37882 -1;37937 -1;27689 -1;32328 -1;29817 -1;33302 -1;35036 \
    -1;38227 -1;37202 -1;38790 -1;38807 -1;38850 -1;39004 -1;39095 -1;39317 -1;39408 -1;39668 -1;3\
    9773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08717 B10368.141;18190 B10368.174;19560 B10368.143;20100 B10368.175;20961 B10368.145;24841 B10\
    368.176;26784 B10368.147;28250 B10368.177;30785 B10368.149;26552 B10368.178;27021 B10368.207;3\
    0900 B10368.179;31040 B10368.153;34892 B10368.180;36825 B10368.155;37882 B10368.181;37937 B103\
    68.157;27689 B10368.182;32328 B10368.159;29817 B10368.183;33302 B10368.161;35036 B10368.184;38\
    227 B10368.163;37202 B10368.185;38790 B10368.223;38807 B10368.186;38850 B10368.167;39004 B1036\
    8.187;39095 B10368.169;39317 B10368.188;39408 B10368.171;39668 B10368.189;39773 B10368.173"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-322185) 33554432, degreeTerms% "08712 1;08716 -\
    1;18547 -1;19615 -1;20100 -1;20961 -1;26428 -1;26850 -1;28250 -1;30785 -1;26728 -1;27073 -1;30\
    900 -1;31040 -1;36779 -1;36875 -1;37882 -1;37937 -1;28532 -1;32705 -1;29817 -1;33302 -1;37085 \
    -1;38735 -1;37202 -1;38790 -1;38886 -1;38929 -1;39004 -1;39095 -1;39486 -1;39577 -1;39668 -1;3\
    9773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08716 B10368.141;18547 B10368.190;19615 B10368.144;20100 B10368.175;20961 B10368.145;26428 B10\
    368.224;26850 B10368.148;28250 B10368.177;30785 B10368.149;26728 B10368.192;27073 B10368.152;3\
    0900 B10368.179;31040 B10368.153;36779 B10368.225;36875 B10368.156;37882 B10368.181;37937 B103\
    68.157;28532 B10368.194;32705 B10368.160;29817 B10368.183;33302 B10368.161;37085 B10368.226;38\
    735 B10368.209;37202 B10368.185;38790 B10368.223;38886 B10368.196;38929 B10368.168;39004 B1036\
    8.187;39095 B10368.169;39486 B10368.197;39577 B10368.172;39668 B10368.189;39773 B10368.173"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-155) 16384, degreeTerms% "08712 1;08715 -1;\
    21858 -1;22754 -1;24841 -1;26784 -1;26428 -1;26850 -1;28250 -1;30785 -1;28135 -1;30519 -1;\
    34892 -1;36825 -1;36779 -1;36875 -1;37882 -1;37937 -1;32229 -1;38162 -1;35036 -1;38227 -1;\
    37085 -1;38735 -1;37202 -1;38790 -1;39161 -1;39239 -1;39317 -1;39408 -1;39486 -1;39577 -1;\
    39668 -1;39773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08715 B10368.141;21858 B10368.198;22754 B10368.146;24841 B10368.176;26784 B10368.147;26428 B10\
    368.224;26850 B10368.148;28250 B10368.177;30785 B10368.149;28135 B10368.199;30519 B10368.154;3\
    4892 B10368.180;36825 B10368.155;36779 B10368.225;36875 B10368.156;37882 B10368.181;37937 B103\
    68.157;32229 B10368.200;38162 B10368.208;35036 B10368.184;38227 B10368.163;37085 B10368.226;38\
    735 B10368.209;37202 B10368.185;38790 B10368.223;39161 B10368.201;39239 B10368.170;39317 B1036\
    8.188;39408 B10368.171;39486 B10368.197;39577 B10368.172;39668 B10368.189;39773 B10368.173"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-354727) 33554432, degreeTerms% "08712 1;08714 -\
    1;22531 -1;22965 -1;26552 -1;27021 -1;26728 -1;27073 -1;30900 -1;31040 -1;28135 -1;30519 -1;34\
    892 -1;36825 -1;36779 -1;36875 -1;37882 -1;37937 -1;38266 -1;38308 -1;38807 -1;38850 -1;38886 \
    -1;38929 -1;39004 -1;39095 -1;39161 -1;39239 -1;39317 -1;39408 -1;39486 -1;39577 -1;39668 -1;3\
    9773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08714 B10368.141;22531 B10368.202;22965 B10368.150;26552 B10368.178;27021 B10368.207;26728 B10\
    368.192;27073 B10368.152;30900 B10368.179;31040 B10368.153;28135 B10368.199;30519 B10368.154;3\
    4892 B10368.180;36825 B10368.155;36779 B10368.225;36875 B10368.156;37882 B10368.181;37937 B103\
    68.157;38266 B10368.203;38308 B10368.166;38807 B10368.186;38850 B10368.167;38886 B10368.196;38\
    929 B10368.168;39004 B10368.187;39095 B10368.169;39161 B10368.201;39239 B10368.170;39317 B1036\
    8.188;39408 B10368.171;39486 B10368.197;39577 B10368.172;39668 B10368.189;39773 B10368.173"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1187827) 33554432, degreeTerms% "08712 1;0\
    8713 -1;26541 -1;32125 -1;27689 -1;32328 -1;28532 -1;32705 -1;29817 -1;33302 -1;32229 -1;3\
    8162 -1;35036 -1;38227 -1;37085 -1;38735 -1;37202 -1;38790 -1;38266 -1;38308 -1;38807 -1;3\
    8850 -1;38886 -1;38929 -1;39004 -1;39095 -1;39161 -1;39239 -1;39317 -1;39408 -1;39486 -1;3\
    9577 -1;39668 -1;39773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08713 B10368.141;26541 B10368.204;32125 B10368.158;27689 B10368.182;32328 B10368.159;28532 B10\
    368.194;32705 B10368.160;29817 B10368.183;33302 B10368.161;32229 B10368.200;38162 B10368.208;3\
    5036 B10368.184;38227 B10368.163;37085 B10368.226;38735 B10368.209;37202 B10368.185;38790 B103\
    68.223;38266 B10368.203;38308 B10368.166;38807 B10368.186;38850 B10368.167;38886 B10368.196;38\
    929 B10368.168;39004 B10368.187;39095 B10368.169;39161 B10368.201;39239 B10368.170;39317 B1036\
    8.188;39408 B10368.171;39486 B10368.197;39577 B10368.172;39668 B10368.189;39773 B10368.173"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-730843) 67108864, degreeTerms% "08719 1;08\
    725 -1;17795 -1;19562 -1;19617 -1;20963 -1;22757 -1;26786 -1;26852 -1;30787 -1;22967 -1;27\
    023 -1;27074 -1;31041 -1;30522 -1;36827 -1;36876 -1;37938 -1;32123 -1;32326 -1;32703 -1;33\
    300 -1;38163 -1;38228 -1;38736 -1;38791 -1;38309 -1;38851 -1;38930 -1;39096 -1;39240 -1;39\
    409 -1;39578 -1;39774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08725 B10368.141;17795 B10368.142;19562 B10368.143;19617 B10368.144;20963 B10368.145;22757 B10\
    368.146;26786 B10368.147;26852 B10368.148;30787 B10368.149;22967 B10368.150;27023 B10368.207;2\
    7074 B10368.152;31041 B10368.153;30522 B10368.154;36827 B10368.155;36876 B10368.156;37938 B103\
    68.157;32123 B10368.158;32326 B10368.159;32703 B10368.160;33300 B10368.161;38163 B10368.208;38\
    228 B10368.163;38736 B10368.209;38791 B10368.223;38309 B10368.166;38851 B10368.167;38930 B1036\
    8.168;39096 B10368.169;39240 B10368.170;39409 B10368.171;39578 B10368.172;39774 B10368.173"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1295421) 16777216, degreeTerms% "08719 1;0\
    8724 -1;18191 -1;19562 -1;20101 -1;20963 -1;24844 -1;26786 -1;28251 -1;30787 -1;26553 -1;2\
    7023 -1;30901 -1;31041 -1;34895 -1;36827 -1;37883 -1;37938 -1;27686 -1;32326 -1;29815 -1;3\
    3300 -1;35038 -1;38228 -1;37203 -1;38791 -1;38808 -1;38851 -1;39005 -1;39096 -1;39318 -1;3\
    9409 -1;39669 -1;39774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08724 B10368.141;18191 B10368.174;19562 B10368.143;20101 B10368.175;20963 B10368.145;24844 B10\
    368.176;26786 B10368.147;28251 B10368.177;30787 B10368.149;26553 B10368.178;27023 B10368.207;3\
    0901 B10368.179;31041 B10368.153;34895 B10368.180;36827 B10368.155;37883 B10368.181;37938 B103\
    68.157;27686 B10368.182;32326 B10368.159;29815 B10368.183;33300 B10368.161;35038 B10368.184;38\
    228 B10368.163;37203 B10368.185;38791 B10368.223;38808 B10368.186;38851 B10368.167;39005 B1036\
    8.187;39096 B10368.169;39318 B10368.188;39409 B10368.171;39669 B10368.189;39774 B10368.173"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-802705) 16777216, degreeTerms% "08719 1;08\
    723 -1;18548 -1;19617 -1;20101 -1;20963 -1;26430 -1;26852 -1;28251 -1;30787 -1;26729 -1;27\
    074 -1;30901 -1;31041 -1;36781 -1;36876 -1;37883 -1;37938 -1;28529 -1;32703 -1;29815 -1;33\
    300 -1;37086 -1;38736 -1;37203 -1;38791 -1;38887 -1;38930 -1;39005 -1;39096 -1;39487 -1;39\
    578 -1;39669 -1;39774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08723 B10368.141;18548 B10368.190;19617 B10368.144;20101 B10368.175;20963 B10368.145;26430 B10\
    368.224;26852 B10368.148;28251 B10368.177;30787 B10368.149;26729 B10368.192;27074 B10368.152;3\
    0901 B10368.179;31041 B10368.153;36781 B10368.225;36876 B10368.156;37883 B10368.181;37938 B103\
    68.157;28529 B10368.194;32703 B10368.160;29815 B10368.183;33300 B10368.161;37086 B10368.226;38\
    736 B10368.209;37203 B10368.185;38791 B10368.223;38887 B10368.196;38930 B10368.168;39005 B1036\
    8.187;39096 B10368.169;39487 B10368.197;39578 B10368.172;39669 B10368.189;39774 B10368.173"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1527997) 33554432, degreeTerms% "08719 1;0\
    8722 -1;21863 -1;22757 -1;24844 -1;26786 -1;26430 -1;26852 -1;28251 -1;30787 -1;28143 -1;3\
    0522 -1;34895 -1;36827 -1;36781 -1;36876 -1;37883 -1;37938 -1;32231 -1;38163 -1;35038 -1;3\
    8228 -1;37086 -1;38736 -1;37203 -1;38791 -1;39162 -1;39240 -1;39318 -1;39409 -1;39487 -1;3\
    9578 -1;39669 -1;39774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08722 B10368.141;21863 B10368.198;22757 B10368.146;24844 B10368.176;26786 B10368.147;26430 B10\
    368.224;26852 B10368.148;28251 B10368.177;30787 B10368.149;28143 B10368.199;30522 B10368.154;3\
    4895 B10368.180;36827 B10368.155;36781 B10368.225;36876 B10368.156;37883 B10368.181;37938 B103\
    68.157;32231 B10368.200;38163 B10368.208;35038 B10368.184;38228 B10368.163;37086 B10368.226;38\
    736 B10368.209;37203 B10368.185;38791 B10368.223;39162 B10368.201;39240 B10368.170;39318 B1036\
    8.188;39409 B10368.171;39487 B10368.197;39578 B10368.172;39669 B10368.189;39774 B10368.173"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-92357) 2097152, degreeTerms% "08719 1;0872\
    1 -1;22532 -1;22967 -1;26553 -1;27023 -1;26729 -1;27074 -1;30901 -1;31041 -1;28143 -1;3052\
    2 -1;34895 -1;36827 -1;36781 -1;36876 -1;37883 -1;37938 -1;38267 -1;38309 -1;38808 -1;3885\
    1 -1;38887 -1;38930 -1;39005 -1;39096 -1;39162 -1;39240 -1;39318 -1;39409 -1;39487 -1;3957\
    8 -1;39669 -1;39774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08721 B10368.141;22532 B10368.202;22967 B10368.150;26553 B10368.178;27023 B10368.207;26729 B10\
    368.192;27074 B10368.152;30901 B10368.179;31041 B10368.153;28143 B10368.199;30522 B10368.154;3\
    4895 B10368.180;36827 B10368.155;36781 B10368.225;36876 B10368.156;37883 B10368.181;37938 B103\
    68.157;38267 B10368.203;38309 B10368.166;38808 B10368.186;38851 B10368.167;38887 B10368.196;38\
    930 B10368.168;39005 B10368.187;39096 B10368.169;39162 B10368.201;39240 B10368.170;39318 B1036\
    8.188;39409 B10368.171;39487 B10368.197;39578 B10368.172;39669 B10368.189;39774 B10368.173"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10480


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1973077) 33554432, degreeTerms% "08719 1;08\
    720 -1;26505 -1;32123 -1;27686 -1;32326 -1;28529 -1;32703 -1;29815 -1;33300 -1;32231 -1;38\
    163 -1;35038 -1;38228 -1;37086 -1;38736 -1;37203 -1;38791 -1;38267 -1;38309 -1;38808 -1;38\
    851 -1;38887 -1;38930 -1;39005 -1;39096 -1;39162 -1;39240 -1;39318 -1;39409 -1;39487 -1;39\
    578 -1;39669 -1;39774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08720 B10368.141;26505 B10368.204;32123 B10368.158;27686 B10368.182;32326 B10368.159;28529 B10\
    368.194;32703 B10368.160;29815 B10368.183;33300 B10368.161;32231 B10368.200;38163 B10368.208;3\
    5038 B10368.184;38228 B10368.163;37086 B10368.226;38736 B10368.209;37203 B10368.185;38791 B103\
    68.223;38267 B10368.203;38309 B10368.166;38808 B10368.186;38851 B10368.167;38887 B10368.196;38\
    930 B10368.168;39005 B10368.187;39096 B10368.169;39162 B10368.201;39240 B10368.170;39318 B1036\
    8.188;39409 B10368.171;39487 B10368.197;39578 B10368.172;39669 B10368.189;39774 B10368.173"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02906 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-418997) 33554432, degreeTerms% "02906 1;02908 -\
    1;08732 -1;10102 -1;10464 -1;11298 -1;12630 -1;13179 -1;13652 -1;14097 -1;13551 -1;14631 -1;14\
    717 -1;14951 -1;14802 -1;15003 -1;15192 -1;15354 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02908 B10368.109;08732 B10368.110;10102 B10368.210;10464 B10368.112;11298 B10368.113;12630 B10\
    368.114;13179 B10368.115;13652 B10368.217;14097 B10368.117;13551 B10368.118;14631 B10368.211;1\
    4717 B10368.222;14951 B10368.121;14802 B10368.122;15003 B10368.212;15192 B10368.124;15354 B103\
    68.125"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02906 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-127839) 8388608, degreeTerms% "02906 1;0292\
    0 -1;05736 -1;10102 -1;07907 -1;11298 -1;07938 -1;13179 -1;10789 -1;14097 -1;10132 -1;1463\
    1 -1;13215 -1;14951 -1;11375 -1;15003 -1;14144 -1;15354 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02920 B10368.109;05736 B10368.126;07907 B10368.127;07938 B10368.128;10789 B10368.129;10102 B10\
    368.210;11298 B10368.113;13179 B10368.115;14097 B10368.117;10132 B10368.227;13215 B10368.131;1\
    1375 B10368.132;14144 B10368.133;14631 B10368.211;14951 B10368.121;15003 B10368.212;15354 B103\
    68.125"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02906 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (68935) 33554432, degreeTerms% "02906 1;02915 -1;\
    06455 -1;10464 -1;07907 -1;11298 -1;10243 -1;13652 -1;10789 -1;14097 -1;12665 -1;14717 -1;1321\
    5 -1;14951 -1;13695 -1;15192 -1;14144 -1;15354 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02915 B10368.109;06455 B10368.134;07907 B10368.127;10243 B10368.228;10789 B10368.129;10464 B10\
    368.112;11298 B10368.113;13652 B10368.217;14097 B10368.117;12665 B10368.136;13215 B10368.131;1\
    3695 B10368.137;14144 B10368.133;14717 B10368.222;14951 B10368.121;15192 B10368.124;15354 B103\
    68.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02906 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3180353) 67108864, degreeTerms% "02906 1;02911 \
    -1;06524 -1;12630 -1;07938 -1;13179 -1;10243 -1;13652 -1;10789 -1;14097 -1;10594 -1;14802 -1;1\
    1375 -1;15003 -1;13695 -1;15192 -1;14144 -1;15354 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02911 B10368.109;06524 B10368.138;07938 B10368.128;10243 B10368.228;10789 B10368.129;12630 B10\
    368.114;13179 B10368.115;13652 B10368.217;14097 B10368.117;10594 B10368.139;11375 B10368.132;1\
    3695 B10368.137;14144 B10368.133;14802 B10368.122;15003 B10368.212;15192 B10368.124;15354 B103\
    68.125"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02906 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1374791) 67108864, degreeTerms% "02906 1;02907 \
    -1;08861 -1;13551 -1;10132 -1;14631 -1;12665 -1;14717 -1;13215 -1;14951 -1;10594 -1;14802 -1;1\
    1375 -1;15003 -1;13695 -1;15192 -1;14144 -1;15354 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02907 B10368.109;08861 B10368.140;10132 B10368.227;12665 B10368.136;13215 B10368.131;10594 B10\
    368.139;11375 B10368.132;13695 B10368.137;14144 B10368.133;13551 B10368.118;14631 B10368.211;1\
    4717 B10368.222;14951 B10368.121;14802 B10368.122;15003 B10368.212;15192 B10368.124;15354 B103\
    68.125"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2272531) 67108864, degreeTerms% "08726 1;08\
    732 -1;17796 -1;19563 -1;19618 -1;20964 -1;22761 -1;26787 -1;26853 -1;30788 -1;22971 -1;27\
    025 -1;27075 -1;31042 -1;30529 -1;36831 -1;36877 -1;37940 -1;32089 -1;32274 -1;32651 -1;33\
    237 -1;38153 -1;38189 -1;38727 -1;38758 -1;38312 -1;38854 -1;38933 -1;39097 -1;39241 -1;39\
    410 -1;39579 -1;39775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08732 B10368.141;17796 B10368.142;19563 B10368.143;19618 B10368.144;20964 B10368.145;22761 B10\
    368.146;26787 B10368.147;26853 B10368.148;30788 B10368.149;22971 B10368.150;27025 B10368.207;2\
    7075 B10368.152;31042 B10368.153;30529 B10368.154;36831 B10368.155;36877 B10368.156;37940 B103\
    68.157;32089 B10368.158;32274 B10368.159;32651 B10368.160;33237 B10368.161;38153 B10368.162;38\
    189 B10368.163;38727 B10368.229;38758 B10368.165;38312 B10368.166;38854 B10368.167;38933 B1036\
    8.168;39097 B10368.169;39241 B10368.170;39410 B10368.171;39579 B10368.172;39775 B10368.173"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-842413) 33554432, degreeTerms% "08726 1;08731 -\
    1;18168 -1;19563 -1;20070 -1;20964 -1;24823 -1;26787 -1;28198 -1;30788 -1;26555 -1;27025 -1;30\
    902 -1;31042 -1;34886 -1;36831 -1;37884 -1;37940 -1;27644 -1;32274 -1;29763 -1;33237 -1;35015 \
    -1;38189 -1;37137 -1;38758 -1;38811 -1;38854 -1;39006 -1;39097 -1;39319 -1;39410 -1;39670 -1;3\
    9775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08731 B10368.141;18168 B10368.174;19563 B10368.143;20070 B10368.175;20964 B10368.145;24823 B10\
    368.176;26787 B10368.147;28198 B10368.177;30788 B10368.149;26555 B10368.178;27025 B10368.207;3\
    0902 B10368.179;31042 B10368.153;34886 B10368.180;36831 B10368.155;37884 B10368.181;37940 B103\
    68.157;27644 B10368.182;32274 B10368.159;29763 B10368.183;33237 B10368.161;35015 B10368.184;38\
    189 B10368.163;37137 B10368.185;38758 B10368.165;38811 B10368.186;38854 B10368.167;39006 B1036\
    8.187;39097 B10368.169;39319 B10368.188;39410 B10368.171;39670 B10368.189;39775 B10368.173"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1421173) 67108864, degreeTerms% "08726 1;08\
    730 -1;18517 -1;19618 -1;20070 -1;20964 -1;26432 -1;26853 -1;28198 -1;30788 -1;26731 -1;27\
    075 -1;30902 -1;31042 -1;36784 -1;36877 -1;37884 -1;37940 -1;28487 -1;32651 -1;29763 -1;33\
    237 -1;37059 -1;38727 -1;37137 -1;38758 -1;38890 -1;38933 -1;39006 -1;39097 -1;39488 -1;39\
    579 -1;39670 -1;39775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08730 B10368.141;18517 B10368.190;19618 B10368.144;20070 B10368.175;20964 B10368.145;26432 B10\
    368.224;26853 B10368.148;28198 B10368.177;30788 B10368.149;26731 B10368.192;27075 B10368.152;3\
    0902 B10368.179;31042 B10368.153;36784 B10368.225;36877 B10368.156;37884 B10368.181;37940 B103\
    68.157;28487 B10368.194;32651 B10368.160;29763 B10368.183;33237 B10368.161;37059 B10368.226;38\
    727 B10368.229;37137 B10368.185;38758 B10368.165;38890 B10368.196;38933 B10368.168;39006 B1036\
    8.187;39097 B10368.169;39488 B10368.197;39579 B10368.172;39670 B10368.189;39775 B10368.173"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-5629) 524288, degreeTerms% "08726 1;08729 -1;21\
    864 -1;22761 -1;24823 -1;26787 -1;26432 -1;26853 -1;28198 -1;30788 -1;28144 -1;30529 -1;34886 \
    -1;36831 -1;36784 -1;36877 -1;37884 -1;37940 -1;32233 -1;38153 -1;35015 -1;38189 -1;37059 -1;3\
    8727 -1;37137 -1;38758 -1;39163 -1;39241 -1;39319 -1;39410 -1;39488 -1;39579 -1;39670 -1;3977\
    5 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08729 B10368.141;21864 B10368.198;22761 B10368.146;24823 B10368.176;26787 B10368.147;26432 B10\
    368.224;26853 B10368.148;28198 B10368.177;30788 B10368.149;28144 B10368.199;30529 B10368.154;3\
    4886 B10368.180;36831 B10368.155;36784 B10368.225;36877 B10368.156;37884 B10368.181;37940 B103\
    68.157;32233 B10368.200;38153 B10368.162;35015 B10368.184;38189 B10368.163;37059 B10368.226;38\
    727 B10368.229;37137 B10368.185;38758 B10368.165;39163 B10368.201;39241 B10368.170;39319 B1036\
    8.188;39410 B10368.171;39488 B10368.197;39579 B10368.172;39670 B10368.189;39775 B10368.173"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-339163) 67108864, degreeTerms% "08726 1;08\
    728 -1;22535 -1;22971 -1;26555 -1;27025 -1;26731 -1;27075 -1;30902 -1;31042 -1;28144 -1;30\
    529 -1;34886 -1;36831 -1;36784 -1;36877 -1;37884 -1;37940 -1;38270 -1;38312 -1;38811 -1;38\
    854 -1;38890 -1;38933 -1;39006 -1;39097 -1;39163 -1;39241 -1;39319 -1;39410 -1;39488 -1;39\
    579 -1;39670 -1;39775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08728 B10368.141;22535 B10368.202;22971 B10368.150;26555 B10368.178;27025 B10368.207;26731 B10\
    368.192;27075 B10368.152;30902 B10368.179;31042 B10368.153;28144 B10368.199;30529 B10368.154;3\
    4886 B10368.180;36831 B10368.155;36784 B10368.225;36877 B10368.156;37884 B10368.181;37940 B103\
    68.157;38270 B10368.203;38312 B10368.166;38811 B10368.186;38854 B10368.167;38890 B10368.196;38\
    933 B10368.168;39006 B10368.187;39097 B10368.169;39163 B10368.201;39241 B10368.170;39319 B1036\
    8.188;39410 B10368.171;39488 B10368.197;39579 B10368.172;39670 B10368.189;39775 B10368.173"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-495689) 67108864, degreeTerms% "08726 1;08\
    727 -1;26520 -1;32089 -1;27644 -1;32274 -1;28487 -1;32651 -1;29763 -1;33237 -1;32233 -1;38\
    153 -1;35015 -1;38189 -1;37059 -1;38727 -1;37137 -1;38758 -1;38270 -1;38312 -1;38811 -1;38\
    854 -1;38890 -1;38933 -1;39006 -1;39097 -1;39163 -1;39241 -1;39319 -1;39410 -1;39488 -1;39\
    579 -1;39670 -1;39775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08727 B10368.141;26520 B10368.204;32089 B10368.158;27644 B10368.182;32274 B10368.159;28487 B10\
    368.194;32651 B10368.160;29763 B10368.183;33237 B10368.161;32233 B10368.200;38153 B10368.162;3\
    5015 B10368.184;38189 B10368.163;37059 B10368.226;38727 B10368.229;37137 B10368.185;38758 B103\
    68.165;38270 B10368.203;38312 B10368.166;38811 B10368.186;38854 B10368.167;38890 B10368.196;38\
    933 B10368.168;39006 B10368.187;39097 B10368.169;39163 B10368.201;39241 B10368.170;39319 B1036\
    8.188;39410 B10368.171;39488 B10368.197;39579 B10368.172;39670 B10368.189;39775 B10368.173"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02883 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (42089) 33554432, degreeTerms% "02883 1;0288\
    4 -1;08739 -1;10129 -1;10674 -1;11385 -1;12598 -1;13223 -1;13710 -1;14159 -1;13558 -1;1461\
    7 -1;14822 -1;15011 -1;14697 -1;14928 -1;15184 -1;15346 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02884 B10368.109;08739 B10368.140;10129 B10368.130;12598 B10368.220;13223 B10368.131;10674 B10\
    368.139;11385 B10368.132;13710 B10368.137;14159 B10368.133;13558 B10368.214;14617 B10368.211;1\
    4697 B10368.222;14928 B10368.121;14822 B10368.122;15011 B10368.212;15184 B10368.124;15346 B103\
    68.125"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02883 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (80197) 67108864, degreeTerms% "02883 1;0289\
    8 -1;05728 -1;10129 -1;07945 -1;11385 -1;07900 -1;13223 -1;10774 -1;14159 -1;10092 -1;1461\
    7 -1;13171 -1;15011 -1;11289 -1;14928 -1;14084 -1;15346 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02898 B10368.109;05728 B10368.126;07900 B10368.127;07945 B10368.128;10774 B10368.129;10092 B10\
    368.210;11289 B10368.113;13171 B10368.115;14084 B10368.117;10129 B10368.130;13223 B10368.131;1\
    1385 B10368.132;14159 B10368.133;14617 B10368.211;14928 B10368.121;15011 B10368.212;15346 B103\
    68.125"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02883 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-106323) 16777216, degreeTerms% "02883 1;02889 \
    -1;06609 -1;10674 -1;07945 -1;11385 -1;10234 -1;13710 -1;10774 -1;14159 -1;12622 -1;14822 -1;1\
    3171 -1;15011 -1;13643 -1;15184 -1;14084 -1;15346 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02889 B10368.109;06609 B10368.138;07945 B10368.128;10234 B10368.228;10774 B10368.129;12622 B10\
    368.114;13171 B10368.115;13643 B10368.217;14084 B10368.117;10674 B10368.139;11385 B10368.132;1\
    3710 B10368.137;14159 B10368.133;14822 B10368.122;15011 B10368.212;15184 B10368.124;15346 B103\
    68.125"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02883 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-9905) 524288, degreeTerms% "02883 1;02893 -1;0\
    6419 -1;12598 -1;07900 -1;13223 -1;10234 -1;13710 -1;10774 -1;14159 -1;10433 -1;14697 -1;1128\
    9 -1;14928 -1;13643 -1;15184 -1;14084 -1;15346 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02893 B10368.109;06419 B10368.134;07900 B10368.127;10234 B10368.228;10774 B10368.129;10433 B10\
    368.112;11289 B10368.113;13643 B10368.217;14084 B10368.117;12598 B10368.220;13223 B10368.131;1\
    3710 B10368.137;14159 B10368.133;14697 B10368.222;14928 B10368.121;15184 B10368.124;15346 B103\
    68.125"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10480
end
end
end
