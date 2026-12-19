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
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows08256
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows08832
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P045

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0136 -/
section
/- ENReplay.Batches.Degree.B0136 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08704


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07343 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1294837) 67108864, degreeTerms% "07343 1;07\
    349 -1;16844 -1;17505 -1;19930 -1;20328 -1;19934 -1;20341 -1;23598 -1;23890 -1;24611 -1;25\
    282 -1;27698 -1;28859 -1;27712 -1;28886 -1;32489 -1;33042 -1;24612 -1;25283 -1;27699 -1;28\
    860 -1;27713 -1;28887 -1;32490 -1;33043 -1;34709 -1;34846 -1;35109 -1;35419 -1;35115 -1;35\
    426 -1;35556 -1;35627 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07349 B08640.65;16844 B08640.66;17505 B08640.67;19930 B08640.132;20328 B08640.69;19934 B08640.\
    70;20341 B08640.71;23598 B08640.72;23890 B08640.73;24611 B08640.74;25282 B08640.75;27698 B0864\
    0.133;28859 B08640.77;27712 B08640.78;28886 B08640.79;32489 B08640.80;33042 B08640.81;24612 B0\
    8640.82;25283 B08640.83;27699 B08640.134;28860 B08640.85;27713 B08640.86;28887 B08640.87;3249\
    0 B08640.88;33043 B08640.89;34709 B08640.130;34846 B08640.91;35109 B08640.92;35419 B08640.93;3\
    5115 B08640.94;35426 B08640.95;35556 B08640.96;35627 B08640.97"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07343 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-145429) 16777216, degreeTerms% "07343 1;07348 -\
    1;17305 -1;17505 -1;20178 -1;20328 -1;20184 -1;20341 -1;23814 -1;23890 -1;25205 -1;25282 -1;28\
    604 -1;28859 -1;28621 -1;28886 -1;32915 -1;33042 -1;25207 -1;25283 -1;28605 -1;28860 -1;28622 \
    -1;28887 -1;32916 -1;33043 -1;34810 -1;34846 -1;35358 -1;35419 -1;35365 -1;35426 -1;35594 -1;3\
    5627 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07348 B08640.65;17305 B08640.98;17505 B08640.67;20178 B08640.99;20328 B08640.69;20184 B08\
      640.100;20341 B08640.71;23814 B08640.101;23890 B08640.73;25205 B08640.102;25282 B08640.7\
      5;28604 B08640.103;28859 B08640.77;28621 B08640.104;28886 B08640.79;32915 B08640.105;330\
      42 B08640.81;25207 B08640.106;25283 B08640.83;28605 B08640.107;28860 B08640.85;28622 B08\
      640.108;28887 B08640.87;32916 B08640.109;33043 B08640.89;34810 B08640.110;34846 B08640.9\
      1;35358 B08640.111;35419 B08640.93;35365 B08640.112;35426 B08640.95;35594 B08640.113;356\
      27 B08640.97"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07343 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-305721) 33554432, degreeTerms% "07343 1;07347 -\
    1;19410 -1;19930 -1;20178 -1;20328 -1;23556 -1;23598 -1;23814 -1;23890 -1;27562 -1;27698 -1;28\
    604 -1;28859 -1;32383 -1;32489 -1;32915 -1;33042 -1;27563 -1;27699 -1;28605 -1;28860 -1;32384 \
    -1;32490 -1;32916 -1;33043 -1;35058 -1;35109 -1;35358 -1;35419 -1;35511 -1;35556 -1;35594 -1;3\
    5627 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07347 B08640.65;19410 B08640.115;19930 B08640.132;20178 B08640.99;20328 B08640.69;23556 B08640\
    .116;23598 B08640.72;23814 B08640.101;23890 B08640.73;27562 B08640.117;27698 B08640.133;28604 \
    B08640.103;28859 B08640.77;32383 B08640.118;32489 B08640.80;32915 B08640.105;33042 B08640.81;2\
    7563 B08640.119;27699 B08640.134;28605 B08640.107;28860 B08640.85;32384 B08640.120;32490 B0864\
    0.88;32916 B08640.109;33043 B08640.89;35058 B08640.121;35109 B08640.92;35358 B08640.111;35419 \
    B08640.93;35511 B08640.122;35556 B08640.96;35594 B08640.113;35627 B08640.97"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07343 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1119553) 67108864, degreeTerms% "07343 1;07\
    346 -1;19432 -1;19934 -1;20184 -1;20341 -1;23556 -1;23598 -1;23814 -1;23890 -1;27592 -1;27\
    712 -1;28621 -1;28886 -1;32383 -1;32489 -1;32915 -1;33042 -1;27593 -1;27713 -1;28622 -1;28\
    887 -1;32384 -1;32490 -1;32916 -1;33043 -1;35064 -1;35115 -1;35365 -1;35426 -1;35511 -1;35\
    556 -1;35594 -1;35627 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07346 B08640.65;19432 B08640.128;19934 B08640.70;20184 B08640.100;20341 B08640.71;23556 B08640\
    .116;23598 B08640.72;23814 B08640.101;23890 B08640.73;27592 B08640.125;27712 B08640.78;28621 B\
    08640.104;28886 B08640.79;32383 B08640.118;32489 B08640.80;32915 B08640.105;33042 B08640.81;27\
    593 B08640.129;27713 B08640.86;28622 B08640.108;28887 B08640.87;32384 B08640.120;32490 B08640.\
    88;32916 B08640.109;33043 B08640.89;35064 B08640.127;35115 B08640.94;35365 B08640.112;35426 B0\
    8640.95;35511 B08640.122;35556 B08640.96;35594 B08640.113;35627 B08640.97"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07343 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1203593) 67108864, degreeTerms% "07343 1;07\
    345 -1;24186 -1;24611 -1;25205 -1;25282 -1;27562 -1;27698 -1;28604 -1;28859 -1;27592 -1;27\
    712 -1;28621 -1;28886 -1;32383 -1;32489 -1;32915 -1;33042 -1;32537 -1;34709 -1;34810 -1;34\
    846 -1;35058 -1;35109 -1;35358 -1;35419 -1;35064 -1;35115 -1;35365 -1;35426 -1;35511 -1;35\
    556 -1;35594 -1;35627 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07345 B08640.65;24186 B08640.124;24611 B08640.74;25205 B08640.102;25282 B08640.75;27562 B08640\
    .117;27698 B08640.133;28604 B08640.103;28859 B08640.77;27592 B08640.125;27712 B08640.78;28621 \
    B08640.104;28886 B08640.79;32383 B08640.118;32489 B08640.80;32915 B08640.105;33042 B08640.81;3\
    2537 B08640.126;34709 B08640.130;34810 B08640.110;34846 B08640.91;35058 B08640.121;35109 B0864\
    0.92;35358 B08640.111;35419 B08640.93;35064 B08640.127;35115 B08640.94;35365 B08640.112;35426 \
    B08640.95;35511 B08640.122;35556 B08640.96;35594 B08640.113;35627 B08640.97"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07343 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-685541) 16777216, degreeTerms% "07343 1;07344 -\
    1;24204 -1;24612 -1;25207 -1;25283 -1;27563 -1;27699 -1;28605 -1;28860 -1;27593 -1;27713 -1;28\
    622 -1;28887 -1;32384 -1;32490 -1;32916 -1;33043 -1;32537 -1;34709 -1;34810 -1;34846 -1;35058 \
    -1;35109 -1;35358 -1;35419 -1;35064 -1;35115 -1;35365 -1;35426 -1;35511 -1;35556 -1;35594 -1;3\
    5627 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07344 B08640.65;24204 B08640.131;24612 B08640.82;25207 B08640.106;25283 B08640.83;27563 B08640\
    .119;27699 B08640.134;28605 B08640.107;28860 B08640.85;27593 B08640.129;27713 B08640.86;28622 \
    B08640.108;28887 B08640.87;32384 B08640.120;32490 B08640.88;32916 B08640.109;33043 B08640.89;3\
    2537 B08640.126;34709 B08640.130;34810 B08640.110;34846 B08640.91;35058 B08640.121;35109 B0864\
    0.92;35358 B08640.111;35419 B08640.93;35064 B08640.127;35115 B08640.94;35365 B08640.112;35426 \
    B08640.95;35511 B08640.122;35556 B08640.96;35594 B08640.113;35627 B08640.97"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07350 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-321953) 33554432, degreeTerms% "07350 1;07355 -\
    1;16845 -1;17506 -1;19929 -1;20330 -1;19935 -1;20343 -1;23599 -1;23893 -1;24613 -2;25284 -2;27\
    697 -2;28862 -2;27715 -2;28889 -2;32494 -2;33047 -2;34710 -1;34847 -1;35110 -1;35420 -1;35116 \
    -1;35427 -1;35557 -1;35628 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07355 B08640.65;16845 B08640.66;17506 B08640.67;19929 B08640.132;20330 B08640.69;19935 B08640.\
    70;20343 B08640.71;23599 B08640.72;23893 B08640.73;24613 B08640.74;25284 B08640.75;27697 B0864\
    0.133;28862 B08640.77;27715 B08640.78;28889 B08640.79;32494 B08640.80;33047 B08640.81;24613 B0\
    8640.82;25284 B08640.83;27697 B08640.134;28862 B08640.85;27715 B08640.86;28889 B08640.87;3249\
    4 B08640.88;33047 B08640.89;34710 B08640.130;34847 B08640.91;35110 B08640.92;35420 B08640.93;3\
    5116 B08640.94;35427 B08640.95;35557 B08640.96;35628 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07350 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-875651) 67108864, degreeTerms% "07350 1;07354 -\
    1;17316 -1;17506 -1;20180 -1;20330 -1;20186 -1;20343 -1;23817 -1;23893 -1;25208 -2;25284 -2;28\
    607 -2;28862 -2;28624 -2;28889 -2;32920 -2;33047 -2;34812 -1;34847 -1;35359 -1;35420 -1;35366 \
    -1;35427 -1;35595 -1;35628 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07354 B08640.65;17316 B08640.98;17506 B08640.67;20180 B08640.99;20330 B08640.69;20186 B08\
      640.100;20343 B08640.71;23817 B08640.101;23893 B08640.73;25208 B08640.102;25284 B08640.7\
      5;28607 B08640.103;28862 B08640.77;28624 B08640.104;28889 B08640.79;32920 B08640.105;330\
      47 B08640.81;25208 B08640.106;25284 B08640.83;28607 B08640.107;28862 B08640.85;28624 B08\
      640.108;28889 B08640.87;32920 B08640.109;33047 B08640.89;34812 B08640.110;34847 B08640.9\
      1;35359 B08640.111;35420 B08640.93;35366 B08640.112;35427 B08640.95;35595 B08640.113;356\
      28 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07350 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-115937) 16777216, degreeTerms% "07350 1;07353 -\
    1;19405 -1;19929 -1;20180 -1;20330 -1;23557 -1;23599 -1;23817 -1;23893 -1;27561 -2;27697 -2;28\
    607 -2;28862 -2;32388 -2;32494 -2;32920 -2;33047 -2;35059 -1;35110 -1;35359 -1;35420 -1;35512 \
    -1;35557 -1;35595 -1;35628 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07353 B08640.65;19405 B08640.115;19929 B08640.132;20180 B08640.99;20330 B08640.69;23557 B08640\
    .116;23599 B08640.72;23817 B08640.101;23893 B08640.73;27561 B08640.117;27697 B08640.133;28607 \
    B08640.103;28862 B08640.77;32388 B08640.118;32494 B08640.80;32920 B08640.105;33047 B08640.81;2\
    7561 B08640.119;27697 B08640.134;28607 B08640.107;28862 B08640.85;32388 B08640.120;32494 B0864\
    0.88;32920 B08640.109;33047 B08640.89;35059 B08640.121;35110 B08640.92;35359 B08640.111;35420 \
    B08640.93;35512 B08640.122;35557 B08640.96;35595 B08640.113;35628 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07350 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1227049) 67108864, degreeTerms% "07350 1;07352 \
    -1;19415 -1;19935 -1;20186 -1;20343 -1;23557 -1;23599 -1;23817 -1;23893 -1;27591 -2;27715 -2;2\
    8624 -2;28889 -2;32388 -2;32494 -2;32920 -2;33047 -2;35065 -1;35116 -1;35366 -1;35427 -1;3551\
    2 -1;35557 -1;35595 -1;35628 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07352 B08640.65;19415 B08640.128;19935 B08640.70;20186 B08640.100;20343 B08640.71;23557 B08640\
    .116;23599 B08640.72;23817 B08640.101;23893 B08640.73;27591 B08640.125;27715 B08640.78;28624 B\
    08640.104;28889 B08640.79;32388 B08640.118;32494 B08640.80;32920 B08640.105;33047 B08640.81;27\
    591 B08640.129;27715 B08640.86;28624 B08640.108;28889 B08640.87;32388 B08640.120;32494 B08640.\
    88;32920 B08640.109;33047 B08640.89;35065 B08640.127;35116 B08640.94;35366 B08640.112;35427 B0\
    8640.95;35512 B08640.122;35557 B08640.96;35595 B08640.113;35628 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07350 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-486395) 67108864, degreeTerms% "07350 1;07\
    351 -1;24205 -1;24613 -1;25208 -1;25284 -1;27561 -1;27697 -1;28607 -1;28862 -1;27591 -1;27\
    715 -1;28624 -1;28889 -1;32388 -1;32494 -1;32920 -1;33047 -1;32548 -1;34710 -1;34812 -1;34\
    847 -1;35059 -1;35110 -1;35359 -1;35420 -1;35065 -1;35116 -1;35366 -1;35427 -1;35512 -1;35\
    557 -1;35595 -1;35628 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07351 B08640.123;24205 B08640.124;24613 B08640.74;25208 B08640.102;25284 B08640.75;27561 \
      B08640.117;27697 B08640.133;28607 B08640.103;28862 B08640.77;27591 B08640.125;27715 B086\
      40.78;28624 B08640.104;28889 B08640.79;32388 B08640.118;32494 B08640.80;32920 B08640.105\
      \x3b33047 B08640.81;32548 B08640.126;34710 B08640.130;34812 B08640.110;34847 B08640.91;3\
      5059 B08640.121;35110 B08640.92;35359 B08640.111;35420 B08640.93;35065 B08640.127;35116 \
      B08640.94;35366 B08640.112;35427 B08640.95;35512 B08640.122;35557 B08640.96;35595 B08640\
      .113;35628 B08640.97"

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
noncomputable def row11 : WeightedRow := ⟨mkRat (-486395) 67108864, degreeTerms% "07350 1;07\
    351 -1;24205 -1;24613 -1;25208 -1;25284 -1;27561 -1;27697 -1;28607 -1;28862 -1;27591 -1;27\
    715 -1;28624 -1;28889 -1;32388 -1;32494 -1;32920 -1;33047 -1;32548 -1;34710 -1;34812 -1;34\
    847 -1;35059 -1;35110 -1;35359 -1;35420 -1;35065 -1;35116 -1;35366 -1;35427 -1;35512 -1;35\
    557 -1;35595 -1;35628 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07356 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-325517) 67108864, degreeTerms% "07356 1;07361 \
    -1;16846 -1;17507 -1;19931 -2;20344 -2;23601 -1;23894 -1;24599 -1;25286 -1;27701 -2;28874 -2;3\
    2495 -1;33048 -1;24614 -1;25294 -1;27710 -2;28891 -2;32502 -1;33056 -1;34700 -1;34848 -1;3511\
    7 -2;35428 -2;35558 -1;35629 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07361 B08640.65;16846 B08640.66;17507 B08640.67;19931 B08640.132;20344 B08640.69;19931 B0\
      8640.135;20344 B08640.71;23601 B08640.72;23894 B08640.73;24599 B08640.138;25286 B08640.7\
      5;27701 B08640.133;28874 B08640.77;27701 B08640.136;28874 B08640.79;32495 B08640.80;3304\
      8 B08640.81;24614 B08640.139;25294 B08640.83;27710 B08640.134;28891 B08640.85;27710 B086\
      40.137;28891 B08640.87;32502 B08640.88;33056 B08640.89;34700 B08640.130;34848 B08640.91;\
      35117 B08640.92;35428 B08640.93;35117 B08640.94;35428 B08640.95;35558 B08640.96;35629 B0\
      8640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07356 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-814459) 67108864, degreeTerms% "07356 1;07360 \
    -1;17317 -1;17507 -1;20187 -2;20344 -2;23818 -1;23894 -1;25210 -1;25286 -1;28609 -2;28874 -2;3\
    2921 -1;33048 -1;25217 -1;25294 -1;28626 -2;28891 -2;32929 -1;33056 -1;34813 -1;34848 -1;3536\
    7 -2;35428 -2;35596 -1;35629 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07360 B08640.65;17317 B08640.98;17507 B08640.67;20187 B08640.99;20344 B08640.69;20187 B08\
      640.100;20344 B08640.71;23818 B08640.101;23894 B08640.73;25210 B08640.102;25286 B08640.7\
      5;28609 B08640.103;28874 B08640.77;28609 B08640.104;28874 B08640.79;32921 B08640.105;330\
      48 B08640.81;25217 B08640.106;25294 B08640.83;28626 B08640.107;28891 B08640.85;28626 B08\
      640.108;28891 B08640.87;32929 B08640.109;33056 B08640.89;34813 B08640.110;34848 B08640.9\
      1;35367 B08640.111;35428 B08640.93;35367 B08640.112;35428 B08640.95;35596 B08640.113;356\
      29 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07356 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-4135) 524288, degreeTerms% "07356 1;07359 \
    -1;19426 -1;19931 -1;20187 -1;20344 -1;23560 -1;23601 -1;23818 -1;23894 -1;27574 -1;27701 \
    -1;28609 -1;28874 -1;32389 -1;32495 -1;32921 -1;33048 -1;27582 -1;27710 -1;28626 -1;28891 \
    -1;32396 -1;32502 -1;32929 -1;33056 -1;35066 -1;35117 -1;35367 -1;35428 -1;35513 -1;35558 \
    -1;35596 -1;35629 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07359 B08640.114;19426 B08640.115;19931 B08640.132;20187 B08640.99;20344 B08640.69;23560 \
      B08640.116;23601 B08640.72;23818 B08640.101;23894 B08640.73;27574 B08640.117;27701 B0864\
      0.133;28609 B08640.103;28874 B08640.77;32389 B08640.118;32495 B08640.80;32921 B08640.105\
      \x3b33048 B08640.81;27582 B08640.119;27710 B08640.134;28626 B08640.107;28891 B08640.85;3\
      2396 B08640.120;32502 B08640.88;32929 B08640.109;33056 B08640.89;35066 B08640.121;35117 \
      B08640.92;35367 B08640.111;35428 B08640.93;35513 B08640.122;35558 B08640.96;35596 B08640\
      .113;35629 B08640.97"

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
noncomputable def row15 : WeightedRow := ⟨mkRat (-4135) 524288, degreeTerms% "07356 1;07359 \
    -1;19426 -1;19931 -1;20187 -1;20344 -1;23560 -1;23601 -1;23818 -1;23894 -1;27574 -1;27701 \
    -1;28609 -1;28874 -1;32389 -1;32495 -1;32921 -1;33048 -1;27582 -1;27710 -1;28626 -1;28891 \
    -1;32396 -1;32502 -1;32929 -1;33056 -1;35066 -1;35117 -1;35367 -1;35428 -1;35513 -1;35558 \
    -1;35596 -1;35629 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08720


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07356 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1247317) 67108864, degreeTerms% "07356 1;07358 \
    -1;24175 -1;24599 -1;25210 -1;25286 -1;27574 -2;27701 -2;28609 -2;28874 -2;32389 -1;32495 -1;3\
    2921 -1;33048 -1;32524 -1;34700 -1;34813 -1;34848 -1;35066 -2;35117 -2;35367 -2;35428 -2;3551\
    3 -1;35558 -1;35596 -1;35629 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07358 B08640.65;24175 B08640.124;24599 B08640.138;25210 B08640.102;25286 B08640.75;27574 \
      B08640.117;27701 B08640.133;28609 B08640.103;28874 B08640.77;27574 B08640.125;27701 B086\
      40.136;28609 B08640.104;28874 B08640.79;32389 B08640.118;32495 B08640.80;32921 B08640.10\
      5;33048 B08640.81;32524 B08640.126;34700 B08640.130;34813 B08640.110;34848 B08640.91;350\
      66 B08640.121;35117 B08640.92;35367 B08640.111;35428 B08640.93;35066 B08640.127;35117 B0\
      8640.94;35367 B08640.112;35428 B08640.95;35513 B08640.122;35558 B08640.96;35596 B08640.1\
      13;35629 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07356 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1147283) 67108864, degreeTerms% "07356 1;07357 \
    -1;24206 -1;24614 -1;25217 -1;25294 -1;27582 -2;27710 -2;28626 -2;28891 -2;32396 -1;32502 -1;3\
    2929 -1;33056 -1;32524 -1;34700 -1;34813 -1;34848 -1;35066 -2;35117 -2;35367 -2;35428 -2;3551\
    3 -1;35558 -1;35596 -1;35629 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07357 B08640.65;24206 B08640.131;24614 B08640.139;25217 B08640.106;25294 B08640.83;27582 \
      B08640.119;27710 B08640.134;28626 B08640.107;28891 B08640.85;27582 B08640.129;27710 B086\
      40.137;28626 B08640.108;28891 B08640.87;32396 B08640.120;32502 B08640.88;32929 B08640.10\
      9;33056 B08640.89;32524 B08640.126;34700 B08640.130;34813 B08640.110;34848 B08640.91;350\
      66 B08640.121;35117 B08640.92;35367 B08640.111;35428 B08640.93;35066 B08640.127;35117 B0\
      8640.94;35367 B08640.112;35428 B08640.95;35513 B08640.122;35558 B08640.96;35596 B08640.1\
      13;35629 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07362 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-58943) 33554432, degreeTerms% "07362 1;0736\
    6 -1;16847 -1;17508 -1;19932 -2;20345 -2;23602 -1;23895 -1;24602 -2;25288 -2;27703 -4;2887\
    6 -4;32496 -2;33049 -2;34701 -1;34849 -1;35118 -2;35429 -2;35559 -1;35630 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07366 B08640.65;16847 B08640.66;17508 B08640.67;19932 B08640.132;20345 B08640.69;19932 B0\
      8640.135;20345 B08640.71;23602 B08640.72;23895 B08640.73;24602 B08640.138;25288 B08640.7\
      5;27703 B08640.133;28876 B08640.77;27703 B08640.136;28876 B08640.79;32496 B08640.80;3304\
      9 B08640.81;24602 B08640.139;25288 B08640.83;27703 B08640.134;28876 B08640.85;27703 B086\
      40.137;28876 B08640.87;32496 B08640.88;33049 B08640.89;34701 B08640.130;34849 B08640.91;\
      35118 B08640.92;35429 B08640.93;35118 B08640.94;35429 B08640.95;35559 B08640.96;35630 B0\
      8640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07362 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-24795) 4194304, degreeTerms% "07362 1;07365 -1;\
    17318 -1;17508 -1;20188 -2;20345 -2;23819 -1;23895 -1;25211 -2;25288 -2;28611 -4;28876 -4;3292\
    2 -2;33049 -2;34814 -1;34849 -1;35368 -2;35429 -2;35597 -1;35630 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07365 B08640.65;17318 B08640.98;17508 B08640.67;20188 B08640.99;20345 B08640.69;20188 B08\
      640.100;20345 B08640.71;23819 B08640.101;23895 B08640.73;25211 B08640.102;25288 B08640.7\
      5;28611 B08640.103;28876 B08640.77;28611 B08640.104;28876 B08640.79;32922 B08640.105;330\
      49 B08640.81;25211 B08640.106;25288 B08640.83;28611 B08640.107;28876 B08640.85;28611 B08\
      640.108;28876 B08640.87;32922 B08640.109;33049 B08640.89;34814 B08640.110;34849 B08640.9\
      1;35368 B08640.111;35429 B08640.93;35368 B08640.112;35429 B08640.95;35597 B08640.113;356\
      30 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07362 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-175411) 67108864, degreeTerms% "07362 1;07364 -\
    1;19427 -1;19932 -1;20188 -1;20345 -1;23561 -1;23602 -1;23819 -1;23895 -1;27575 -2;27703 -2;28\
    611 -2;28876 -2;32390 -2;32496 -2;32922 -2;33049 -2;35067 -1;35118 -1;35368 -1;35429 -1;35514 \
    -1;35559 -1;35597 -1;35630 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07364 B08640.114;19427 B08640.115;19932 B08640.132;20188 B08640.99;20345 B08640.69;23561 \
      B08640.116;23602 B08640.72;23819 B08640.101;23895 B08640.73;27575 B08640.117;27703 B0864\
      0.133;28611 B08640.103;28876 B08640.77;32390 B08640.118;32496 B08640.80;32922 B08640.105\
      \x3b33049 B08640.81;27575 B08640.119;27703 B08640.134;28611 B08640.107;28876 B08640.85;3\
      2390 B08640.120;32496 B08640.88;32922 B08640.109;33049 B08640.89;35067 B08640.121;35118 \
      B08640.92;35368 B08640.111;35429 B08640.93;35514 B08640.122;35559 B08640.96;35597 B08640\
      .113;35630 B08640.97"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-175411) 67108864, degreeTerms% "07362 1;07364 -\
    1;19427 -1;19932 -1;20188 -1;20345 -1;23561 -1;23602 -1;23819 -1;23895 -1;27575 -2;27703 -2;28\
    611 -2;28876 -2;32390 -2;32496 -2;32922 -2;33049 -2;35067 -1;35118 -1;35368 -1;35429 -1;35514 \
    -1;35559 -1;35597 -1;35630 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07362 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-195605) 33554432, degreeTerms% "07362 1;07363 -\
    1;24180 -1;24602 -1;25211 -1;25288 -1;27575 -2;27703 -2;28611 -2;28876 -2;32390 -1;32496 -1;32\
    922 -1;33049 -1;32527 -1;34701 -1;34814 -1;34849 -1;35067 -2;35118 -2;35368 -2;35429 -2;35514 \
    -1;35559 -1;35597 -1;35630 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07363 B08640.123;24180 B08640.124;24602 B08640.138;25211 B08640.102;25288 B08640.75;27575 B086\
    40.117;27703 B08640.133;28611 B08640.103;28876 B08640.77;27575 B08640.125;27703 B08640.136;286\
    11 B08640.104;28876 B08640.79;32390 B08640.118;32496 B08640.80;32922 B08640.105;33049 B08640.8\
    1;32527 B08640.126;34701 B08640.130;34814 B08640.110;34849 B08640.91;35067 B08640.121;35118 B0\
    8640.92;35368 B08640.111;35429 B08640.93;35067 B08640.127;35118 B08640.94;35368 B08640.112;354\
    29 B08640.95;35514 B08640.122;35559 B08640.96;35597 B08640.113;35630 B08640.97"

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

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-195605) 33554432, degreeTerms% "07362 1;07363 -\
    1;24180 -1;24602 -1;25211 -1;25288 -1;27575 -2;27703 -2;28611 -2;28876 -2;32390 -1;32496 -1;32\
    922 -1;33049 -1;32527 -1;34701 -1;34814 -1;34849 -1;35067 -2;35118 -2;35368 -2;35429 -2;35514 \
    -1;35559 -1;35597 -1;35630 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07367 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-357527) 16777216, degreeTerms% "07367 1;07372 -\
    1;16849 -1;17509 -1;19935 -2;20347 -2;23603 -1;23897 -1;24604 -1;25289 -1;27707 -2;28878 -2;32\
    497 -1;33051 -1;24618 -1;25296 -1;27715 -2;28894 -2;32504 -1;33059 -1;34704 -1;34851 -1;35122 \
    -2;35434 -2;35563 -1;35633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07372 B08640.65;16849 B08640.66;17509 B08640.67;19935 B08640.132;20347 B08640.69;19935 B0\
      8640.135;20347 B08640.71;23603 B08640.72;23897 B08640.73;24604 B08640.138;25289 B08640.7\
      5;27707 B08640.133;28878 B08640.77;27707 B08640.136;28878 B08640.79;32497 B08640.80;3305\
      1 B08640.81;24618 B08640.139;25296 B08640.83;27715 B08640.134;28894 B08640.85;27715 B086\
      40.137;28894 B08640.87;32504 B08640.88;33059 B08640.89;34704 B08640.130;34851 B08640.91;\
      35122 B08640.92;35434 B08640.93;35122 B08640.94;35434 B08640.95;35563 B08640.96;35633 B0\
      8640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07367 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-788301) 67108864, degreeTerms% "07367 1;07371 -\
    1;17306 -1;17509 -1;20190 -2;20347 -2;23821 -1;23897 -1;25212 -1;25289 -1;28613 -2;28878 -2;32\
    924 -1;33051 -1;25220 -1;25296 -1;28629 -2;28894 -2;32932 -1;33059 -1;34816 -1;34851 -1;35373 \
    -2;35434 -2;35600 -1;35633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07371 B08640.65;17306 B08640.98;17509 B08640.67;20190 B08640.99;20347 B08640.69;20190 B08\
      640.100;20347 B08640.71;23821 B08640.101;23897 B08640.73;25212 B08640.102;25289 B08640.7\
      5;28613 B08640.103;28878 B08640.77;28613 B08640.104;28878 B08640.79;32924 B08640.105;330\
      51 B08640.81;25220 B08640.106;25296 B08640.83;28629 B08640.107;28894 B08640.85;28629 B08\
      640.108;28894 B08640.87;32932 B08640.109;33059 B08640.89;34816 B08640.110;34851 B08640.9\
      1;35373 B08640.111;35434 B08640.93;35373 B08640.112;35434 B08640.95;35600 B08640.113;356\
      33 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07367 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (262647) 67108864, degreeTerms% "07367 1;07370 -\
    1;19429 -1;19935 -1;20190 -1;20347 -1;23562 -1;23603 -1;23821 -1;23897 -1;27579 -1;27707 -1;28\
    613 -1;28878 -1;32391 -1;32497 -1;32924 -1;33051 -1;27587 -1;27715 -1;28629 -1;28894 -1;32398 \
    -1;32504 -1;32932 -1;33059 -1;35071 -1;35122 -1;35373 -1;35434 -1;35518 -1;35563 -1;35600 -1;3\
    5633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07370 B08640.114;19429 B08640.115;19935 B08640.132;20190 B08640.99;20347 B08640.69;23562 \
      B08640.116;23603 B08640.72;23821 B08640.101;23897 B08640.73;27579 B08640.117;27707 B0864\
      0.133;28613 B08640.103;28878 B08640.77;32391 B08640.118;32497 B08640.80;32924 B08640.105\
      \x3b33051 B08640.81;27587 B08640.119;27715 B08640.134;28629 B08640.107;28894 B08640.85;3\
      2398 B08640.120;32504 B08640.88;32932 B08640.109;33059 B08640.89;35071 B08640.121;35122 \
      B08640.92;35373 B08640.111;35434 B08640.93;35518 B08640.122;35563 B08640.96;35600 B08640\
      .113;35633 B08640.97"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (262647) 67108864, degreeTerms% "07367 1;07370 -\
    1;19429 -1;19935 -1;20190 -1;20347 -1;23562 -1;23603 -1;23821 -1;23897 -1;27579 -1;27707 -1;28\
    613 -1;28878 -1;32391 -1;32497 -1;32924 -1;33051 -1;27587 -1;27715 -1;28629 -1;28894 -1;32398 \
    -1;32504 -1;32932 -1;33059 -1;35071 -1;35122 -1;35373 -1;35434 -1;35518 -1;35563 -1;35600 -1;3\
    5633 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07367 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-153801) 67108864, degreeTerms% "07367 1;07369 \
    -1;24176 -1;24604 -1;25212 -1;25289 -1;27579 -2;27707 -2;28613 -2;28878 -2;32391 -1;32497 -1;3\
    2924 -1;33051 -1;32525 -1;34704 -1;34816 -1;34851 -1;35071 -2;35122 -2;35373 -2;35434 -2;3551\
    8 -1;35563 -1;35600 -1;35633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07369 B08640.65;24176 B08640.124;24604 B08640.138;25212 B08640.102;25289 B08640.75;27579 \
      B08640.117;27707 B08640.133;28613 B08640.103;28878 B08640.77;27579 B08640.125;27707 B086\
      40.136;28613 B08640.104;28878 B08640.79;32391 B08640.118;32497 B08640.80;32924 B08640.10\
      5;33051 B08640.81;32525 B08640.126;34704 B08640.130;34816 B08640.110;34851 B08640.91;350\
      71 B08640.121;35122 B08640.92;35373 B08640.111;35434 B08640.93;35071 B08640.127;35122 B0\
      8640.94;35373 B08640.112;35434 B08640.95;35518 B08640.122;35563 B08640.96;35600 B08640.1\
      13;35633 B08640.97"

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

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07367 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-61521) 16777216, degreeTerms% "07367 1;07368 -\
    1;24207 -1;24618 -1;25220 -1;25296 -1;27587 -2;27715 -2;28629 -2;28894 -2;32398 -1;32504 -1;32\
    932 -1;33059 -1;32525 -1;34704 -1;34816 -1;34851 -1;35071 -2;35122 -2;35373 -2;35434 -2;35518 \
    -1;35563 -1;35600 -1;35633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07368 B08640.65;24207 B08640.131;24618 B08640.139;25220 B08640.106;25296 B08640.83;27587 \
      B08640.119;27715 B08640.134;28629 B08640.107;28894 B08640.85;27587 B08640.129;27715 B086\
      40.137;28629 B08640.108;28894 B08640.87;32398 B08640.120;32504 B08640.88;32932 B08640.10\
      9;33059 B08640.89;32525 B08640.126;34704 B08640.130;34816 B08640.110;34851 B08640.91;350\
      71 B08640.121;35122 B08640.92;35373 B08640.111;35434 B08640.93;35071 B08640.127;35122 B0\
      8640.94;35373 B08640.112;35434 B08640.95;35518 B08640.122;35563 B08640.96;35600 B08640.1\
      13;35633 B08640.97"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07373 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-254883) 33554432, degreeTerms% "07373 1;07378 \
    -1;16850 -1;17510 -1;19936 -2;20348 -2;23604 -1;23898 -1;24606 -1;25291 -1;27708 -2;28879 -2;3\
    2498 -1;33052 -1;24616 -1;25295 -1;27714 -2;28893 -2;32503 -1;33058 -1;34705 -1;34852 -1;3512\
    3 -2;35435 -2;35564 -1;35634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07378 B08640.65;16850 B08640.66;17510 B08640.67;19936 B08640.132;20348 B08640.69;19936 B0\
      8640.135;20348 B08640.71;23604 B08640.72;23898 B08640.73;24606 B08640.138;25291 B08640.7\
      5;27708 B08640.133;28879 B08640.77;27708 B08640.136;28879 B08640.79;32498 B08640.80;3305\
      2 B08640.81;24616 B08640.139;25295 B08640.83;27714 B08640.134;28893 B08640.85;27714 B086\
      40.137;28893 B08640.87;32503 B08640.88;33058 B08640.89;34705 B08640.130;34852 B08640.91;\
      35123 B08640.92;35435 B08640.93;35123 B08640.94;35435 B08640.95;35564 B08640.96;35634 B0\
      8640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07373 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-684121) 67108864, degreeTerms% "07373 1;07377 \
    -1;17307 -1;17510 -1;20191 -2;20348 -2;23822 -1;23898 -1;25214 -1;25291 -1;28614 -2;28879 -2;3\
    2925 -1;33052 -1;25218 -1;25295 -1;28628 -2;28893 -2;32931 -1;33058 -1;34817 -1;34852 -1;3537\
    4 -2;35435 -2;35601 -1;35634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07377 B08640.65;17307 B08640.140;17510 B08640.67;20191 B08640.99;20348 B08640.69;20191 B08640.\
    100;20348 B08640.71;23822 B08640.101;23898 B08640.73;25214 B08640.102;25291 B08640.75;28614 B0\
    8640.103;28879 B08640.77;28614 B08640.104;28879 B08640.79;32925 B08640.105;33052 B08640.81;252\
    18 B08640.106;25295 B08640.83;28628 B08640.107;28893 B08640.85;28628 B08640.108;28893 B08640.8\
    7;32931 B08640.109;33058 B08640.89;34817 B08640.110;34852 B08640.91;35374 B08640.111;35435 B08\
    640.93;35374 B08640.112;35435 B08640.95;35601 B08640.113;35634 B08640.97"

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

end EN.Certificate.ReplayDegreeRows.Rows08720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08736


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07373 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-306333) 67108864, degreeTerms% "07373 1;07376 -\
    1;19430 -1;19936 -1;20191 -1;20348 -1;23563 -1;23604 -1;23822 -1;23898 -1;27580 -1;27708 -1;28\
    614 -1;28879 -1;32392 -1;32498 -1;32925 -1;33052 -1;27586 -1;27714 -1;28628 -1;28893 -1;32397 \
    -1;32503 -1;32931 -1;33058 -1;35072 -1;35123 -1;35374 -1;35435 -1;35519 -1;35564 -1;35601 -1;3\
    5634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07376 B08640.114;19430 B08640.115;19936 B08640.132;20191 B08640.99;20348 B08640.69;23563 \
      B08640.116;23604 B08640.72;23822 B08640.101;23898 B08640.73;27580 B08640.117;27708 B0864\
      0.133;28614 B08640.103;28879 B08640.77;32392 B08640.118;32498 B08640.80;32925 B08640.105\
      \x3b33052 B08640.81;27586 B08640.119;27714 B08640.134;28628 B08640.107;28893 B08640.85;3\
      2397 B08640.120;32503 B08640.88;32931 B08640.109;33058 B08640.89;35072 B08640.121;35123 \
      B08640.92;35374 B08640.111;35435 B08640.93;35519 B08640.122;35564 B08640.96;35601 B08640\
      .113;35634 B08640.97"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-306333) 67108864, degreeTerms% "07373 1;07376 -\
    1;19430 -1;19936 -1;20191 -1;20348 -1;23563 -1;23604 -1;23822 -1;23898 -1;27580 -1;27708 -1;28\
    614 -1;28879 -1;32392 -1;32498 -1;32925 -1;33052 -1;27586 -1;27714 -1;28628 -1;28893 -1;32397 \
    -1;32503 -1;32931 -1;33058 -1;35072 -1;35123 -1;35374 -1;35435 -1;35519 -1;35564 -1;35601 -1;3\
    5634 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07373 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-381155) 33554432, degreeTerms% "07373 1;07375 -\
    1;24181 -1;24606 -1;25214 -1;25291 -1;27580 -2;27708 -2;28614 -2;28879 -2;32392 -1;32498 -1;32\
    925 -1;33052 -1;32528 -1;34705 -1;34817 -1;34852 -1;35072 -2;35123 -2;35374 -2;35435 -2;35519 \
    -1;35564 -1;35601 -1;35634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07375 B08640.65;24181 B08640.124;24606 B08640.138;25214 B08640.102;25291 B08640.75;27580 \
      B08640.117;27708 B08640.133;28614 B08640.103;28879 B08640.77;27580 B08640.125;27708 B086\
      40.136;28614 B08640.104;28879 B08640.79;32392 B08640.118;32498 B08640.80;32925 B08640.10\
      5;33052 B08640.81;32528 B08640.126;34705 B08640.130;34817 B08640.110;34852 B08640.91;350\
      72 B08640.121;35123 B08640.92;35374 B08640.111;35435 B08640.93;35072 B08640.127;35123 B0\
      8640.94;35374 B08640.112;35435 B08640.95;35519 B08640.122;35564 B08640.96;35601 B08640.1\
      13;35634 B08640.97"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07373 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-324809) 33554432, degreeTerms% "07373 1;07374 -\
    1;24187 -1;24616 -1;25218 -1;25295 -1;27586 -2;27714 -2;28628 -2;28893 -2;32397 -1;32503 -1;32\
    931 -1;33058 -1;32528 -1;34705 -1;34817 -1;34852 -1;35072 -2;35123 -2;35374 -2;35435 -2;35519 \
    -1;35564 -1;35601 -1;35634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07374 B08640.65;24187 B08640.131;24616 B08640.139;25218 B08640.106;25295 B08640.83;27586 \
      B08640.119;27714 B08640.134;28628 B08640.107;28893 B08640.85;27586 B08640.129;27714 B086\
      40.137;28628 B08640.108;28893 B08640.87;32397 B08640.120;32503 B08640.88;32931 B08640.10\
      9;33058 B08640.89;32528 B08640.126;34705 B08640.130;34817 B08640.110;34852 B08640.91;350\
      72 B08640.121;35123 B08640.92;35374 B08640.111;35435 B08640.93;35072 B08640.127;35123 B0\
      8640.94;35374 B08640.112;35435 B08640.95;35519 B08640.122;35564 B08640.96;35601 B08640.1\
      13;35634 B08640.97"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07379 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-908103) 67108864, degreeTerms% "07379 1;07384 -\
    1;16851 -1;17511 -1;19934 -2;20350 -2;23605 -1;23900 -1;24607 -1;25292 -1;27706 -2;28881 -2;32\
    501 -1;33055 -1;24619 -1;25297 -1;27713 -2;28896 -2;32507 -1;33062 -1;34706 -1;34853 -1;35124 \
    -2;35436 -2;35565 -1;35635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07384 B08640.65;16851 B08640.66;17511 B08640.67;19934 B08640.132;20350 B08640.69;19934 B0\
      8640.135;20350 B08640.71;23605 B08640.72;23900 B08640.73;24607 B08640.138;25292 B08640.7\
      5;27706 B08640.133;28881 B08640.77;27706 B08640.136;28881 B08640.79;32501 B08640.80;3305\
      5 B08640.81;24619 B08640.139;25297 B08640.83;27713 B08640.134;28896 B08640.85;27713 B086\
      40.137;28896 B08640.87;32507 B08640.88;33062 B08640.89;34706 B08640.130;34853 B08640.91;\
      35124 B08640.92;35436 B08640.93;35124 B08640.94;35436 B08640.95;35565 B08640.96;35635 B0\
      8640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07379 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-620339) 67108864, degreeTerms% "07379 1;07383 -\
    1;17319 -1;17511 -1;20193 -2;20350 -2;23824 -1;23900 -1;25215 -1;25292 -1;28616 -2;28881 -2;32\
    928 -1;33055 -1;25221 -1;25297 -1;28631 -2;28896 -2;32935 -1;33062 -1;34820 -1;34853 -1;35375 \
    -2;35436 -2;35602 -1;35635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07383 B08640.65;17319 B08640.98;17511 B08640.67;20193 B08640.99;20350 B08640.69;20193 B08\
      640.100;20350 B08640.71;23824 B08640.101;23900 B08640.73;25215 B08640.102;25292 B08640.7\
      5;28616 B08640.103;28881 B08640.77;28616 B08640.104;28881 B08640.79;32928 B08640.105;330\
      55 B08640.81;25221 B08640.106;25297 B08640.83;28631 B08640.107;28896 B08640.85;28631 B08\
      640.108;28896 B08640.87;32935 B08640.109;33062 B08640.89;34820 B08640.110;34853 B08640.9\
      1;35375 B08640.111;35436 B08640.93;35375 B08640.112;35436 B08640.95;35602 B08640.113;356\
      35 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07379 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-780985) 67108864, degreeTerms% "07379 1;07382 -\
    1;19414 -1;19934 -1;20193 -1;20350 -1;23564 -1;23605 -1;23824 -1;23900 -1;27578 -1;27706 -1;28\
    616 -1;28881 -1;32395 -1;32501 -1;32928 -1;33055 -1;27585 -1;27713 -1;28631 -1;28896 -1;32401 \
    -1;32507 -1;32935 -1;33062 -1;35073 -1;35124 -1;35375 -1;35436 -1;35520 -1;35565 -1;35602 -1;3\
    5635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07382 B08640.114;19414 B08640.115;19934 B08640.132;20193 B08640.99;20350 B08640.69;23564 \
      B08640.116;23605 B08640.72;23824 B08640.101;23900 B08640.73;27578 B08640.117;27706 B0864\
      0.133;28616 B08640.103;28881 B08640.77;32395 B08640.118;32501 B08640.80;32928 B08640.105\
      \x3b33055 B08640.81;27585 B08640.119;27713 B08640.134;28631 B08640.107;28896 B08640.85;3\
      2401 B08640.120;32507 B08640.88;32935 B08640.109;33062 B08640.89;35073 B08640.121;35124 \
      B08640.92;35375 B08640.111;35436 B08640.93;35520 B08640.122;35565 B08640.96;35602 B08640\
      .113;35635 B08640.97"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-780985) 67108864, degreeTerms% "07379 1;07382 -\
    1;19414 -1;19934 -1;20193 -1;20350 -1;23564 -1;23605 -1;23824 -1;23900 -1;27578 -1;27706 -1;28\
    616 -1;28881 -1;32395 -1;32501 -1;32928 -1;33055 -1;27585 -1;27713 -1;28631 -1;28896 -1;32401 \
    -1;32507 -1;32935 -1;33062 -1;35073 -1;35124 -1;35375 -1;35436 -1;35520 -1;35565 -1;35602 -1;3\
    5635 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07379 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-50839) 2097152, degreeTerms% "07379 1;0738\
    1 -1;24182 -1;24607 -1;25215 -1;25292 -1;27578 -2;27706 -2;28616 -2;28881 -2;32395 -1;3250\
    1 -1;32928 -1;33055 -1;32532 -1;34706 -1;34820 -1;34853 -1;35073 -2;35124 -2;35375 -2;3543\
    6 -2;35520 -1;35565 -1;35602 -1;35635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07381 B08640.65;24182 B08640.124;24607 B08640.138;25215 B08640.102;25292 B08640.75;27578 \
      B08640.117;27706 B08640.133;28616 B08640.103;28881 B08640.77;27578 B08640.125;27706 B086\
      40.136;28616 B08640.104;28881 B08640.79;32395 B08640.118;32501 B08640.80;32928 B08640.10\
      5;33055 B08640.81;32532 B08640.126;34706 B08640.130;34820 B08640.110;34853 B08640.91;350\
      73 B08640.121;35124 B08640.92;35375 B08640.111;35436 B08640.93;35073 B08640.127;35124 B0\
      8640.94;35375 B08640.112;35436 B08640.95;35520 B08640.122;35565 B08640.96;35602 B08640.1\
      13;35635 B08640.97"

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

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07379 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1255741) 33554432, degreeTerms% "07379 1;07380 \
    -1;24208 -1;24619 -1;25221 -1;25297 -1;27585 -2;27713 -2;28631 -2;28896 -2;32401 -1;32507 -1;3\
    2935 -1;33062 -1;32532 -1;34706 -1;34820 -1;34853 -1;35073 -2;35124 -2;35375 -2;35436 -2;3552\
    0 -1;35565 -1;35602 -1;35635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07380 B08640.65;24208 B08640.131;24619 B08640.139;25221 B08640.106;25297 B08640.83;27585 \
      B08640.119;27713 B08640.134;28631 B08640.107;28896 B08640.85;27585 B08640.129;27713 B086\
      40.137;28631 B08640.108;28896 B08640.87;32401 B08640.120;32507 B08640.88;32935 B08640.10\
      9;33062 B08640.89;32532 B08640.126;34706 B08640.130;34820 B08640.110;34853 B08640.91;350\
      73 B08640.121;35124 B08640.92;35375 B08640.111;35436 B08640.93;35073 B08640.127;35124 B0\
      8640.94;35375 B08640.112;35436 B08640.95;35520 B08640.122;35565 B08640.96;35602 B08640.1\
      13;35635 B08640.97"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07385 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-824629) 33554432, degreeTerms% "07385 1;07390 \
    -1;16855 -1;17512 -1;19937 -2;20355 -2;23606 -1;23905 -1;24620 -1;25299 -1;27717 -2;28904 -2;3\
    2508 -1;33069 -1;24623 -1;25304 -1;27722 -2;28909 -2;32513 -1;33074 -1;34711 -1;34857 -1;3513\
    4 -2;35451 -2;35576 -1;35636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07390 B08640.65;16855 B08640.66;17512 B08640.67;19937 B08640.68;20355 B08640.69;19937 B08640.7\
    0;20355 B08640.71;23606 B08640.72;23905 B08640.73;24620 B08640.74;25299 B08640.75;27717 B08640\
    .76;28904 B08640.77;27717 B08640.78;28904 B08640.79;32508 B08640.80;33069 B08640.81;24623 B086\
    40.82;25304 B08640.83;27722 B08640.84;28909 B08640.85;27722 B08640.86;28909 B08640.87;32513 B0\
    8640.88;33074 B08640.89;34711 B08640.130;34857 B08640.91;35134 B08640.92;35451 B08640.93;3513\
    4 B08640.94;35451 B08640.95;35576 B08640.96;35636 B08640.97"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07385 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-822223) 33554432, degreeTerms% "07385 1;07389 \
    -1;17302 -1;17512 -1;20198 -2;20355 -2;23829 -1;23905 -1;25223 -1;25299 -1;28639 -2;28904 -2;3\
    2942 -1;33069 -1;25232 -1;25304 -1;28644 -2;28909 -2;32947 -1;33074 -1;34825 -1;34857 -1;3539\
    0 -2;35451 -2;35603 -1;35636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07389 B08640.65;17302 B08640.98;17512 B08640.67;20198 B08640.99;20355 B08640.69;20198 B08\
      640.100;20355 B08640.71;23829 B08640.101;23905 B08640.73;25223 B08640.102;25299 B08640.7\
      5;28639 B08640.103;28904 B08640.77;28639 B08640.104;28904 B08640.79;32942 B08640.105;330\
      69 B08640.81;25232 B08640.106;25304 B08640.83;28644 B08640.107;28909 B08640.85;28644 B08\
      640.108;28909 B08640.87;32947 B08640.109;33074 B08640.89;34825 B08640.110;34857 B08640.9\
      1;35390 B08640.111;35451 B08640.93;35390 B08640.112;35451 B08640.95;35603 B08640.113;356\
      36 B08640.97"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07385 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-5289) 4194304, degreeTerms% "07385 1;0738\
    8 -1;19433 -1;19937 -1;20198 -1;20355 -1;23566 -1;23606 -1;23829 -1;23905 -1;27604 -1;2771\
    7 -1;28639 -1;28904 -1;32402 -1;32508 -1;32942 -1;33069 -1;27607 -1;27722 -1;28644 -1;2890\
    9 -1;32407 -1;32513 -1;32947 -1;33074 -1;35083 -1;35134 -1;35390 -1;35451 -1;35531 -1;3557\
    6 -1;35603 -1;35636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07388 B08640.114;19433 B08640.115;19937 B08640.68;20198 B08640.99;20355 B08640.69;23566 B08640\
    .116;23606 B08640.72;23829 B08640.101;23905 B08640.73;27604 B08640.117;27717 B08640.76;28639 B\
    08640.103;28904 B08640.77;32402 B08640.118;32508 B08640.80;32942 B08640.105;33069 B08640.81;27\
    607 B08640.119;27722 B08640.84;28644 B08640.107;28909 B08640.85;32407 B08640.120;32513 B08640.\
    88;32947 B08640.109;33074 B08640.89;35083 B08640.121;35134 B08640.92;35390 B08640.111;35451 B0\
    8640.93;35531 B08640.122;35576 B08640.96;35603 B08640.113;35636 B08640.97"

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

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5289) 4194304, degreeTerms% "07385 1;0738\
    8 -1;19433 -1;19937 -1;20198 -1;20355 -1;23566 -1;23606 -1;23829 -1;23905 -1;27604 -1;2771\
    7 -1;28639 -1;28904 -1;32402 -1;32508 -1;32942 -1;33069 -1;27607 -1;27722 -1;28644 -1;2890\
    9 -1;32407 -1;32513 -1;32947 -1;33074 -1;35083 -1;35134 -1;35390 -1;35451 -1;35531 -1;3557\
    6 -1;35603 -1;35636 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07385 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-567803) 67108864, degreeTerms% "07385 1;07387 \
    -1;24183 -1;24620 -1;25223 -1;25299 -1;27604 -2;27717 -2;28639 -2;28904 -2;32402 -1;32508 -1;3\
    2942 -1;33069 -1;32533 -1;34711 -1;34825 -1;34857 -1;35083 -2;35134 -2;35390 -2;35451 -2;3553\
    1 -1;35576 -1;35603 -1;35636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07387 B08640.65;24183 B08640.124;24620 B08640.74;25223 B08640.102;25299 B08640.75;27604 B08640\
    .117;27717 B08640.76;28639 B08640.103;28904 B08640.77;27604 B08640.125;27717 B08640.78;28639 B\
    08640.104;28904 B08640.79;32402 B08640.118;32508 B08640.80;32942 B08640.105;33069 B08640.81;32\
    533 B08640.126;34711 B08640.130;34825 B08640.110;34857 B08640.91;35083 B08640.121;35134 B08640\
    .92;35390 B08640.111;35451 B08640.93;35083 B08640.127;35134 B08640.94;35390 B08640.112;35451 B\
    08640.95;35531 B08640.122;35576 B08640.96;35603 B08640.113;35636 B08640.97"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07385 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1204455) 67108864, degreeTerms% "07385 1;0\
    7386 -1;24209 -1;24623 -1;25232 -1;25304 -1;27607 -2;27722 -2;28644 -2;28909 -2;32407 -1;3\
    2513 -1;32947 -1;33074 -1;32533 -1;34711 -1;34825 -1;34857 -1;35083 -2;35134 -2;35390 -2;3\
    5451 -2;35531 -1;35576 -1;35603 -1;35636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07386 B08640.65;24209 B08640.131;24623 B08640.82;25232 B08640.106;25304 B08640.83;27607 B08640\
    .119;27722 B08640.84;28644 B08640.107;28909 B08640.85;27607 B08640.129;27722 B08640.86;28644 B\
    08640.108;28909 B08640.87;32407 B08640.120;32513 B08640.88;32947 B08640.109;33074 B08640.89;32\
    533 B08640.126;34711 B08640.130;34825 B08640.110;34857 B08640.91;35083 B08640.121;35134 B08640\
    .92;35390 B08640.111;35451 B08640.93;35083 B08640.127;35134 B08640.94;35390 B08640.112;35451 B\
    08640.95;35531 B08640.122;35576 B08640.96;35603 B08640.113;35636 B08640.97"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08752


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07391 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-605779) 67108864, degreeTerms% "07391 1;07395 -\
    1;16856 -1;17513 -1;19938 -2;20356 -2;23607 -1;23906 -1;24621 -2;25301 -2;27718 -4;28905 -4;32\
    509 -2;33070 -2;34712 -1;34858 -1;35135 -2;35452 -2;35577 -1;35637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07395 B08640.65;16856 B08640.66;17513 B08640.67;19938 B08640.68;20356 B08640.69;19938 B08640.7\
    0;20356 B08640.71;23607 B08640.72;23906 B08640.73;24621 B08640.74;25301 B08640.75;27718 B08640\
    .76;28905 B08640.77;27718 B08640.78;28905 B08640.79;32509 B08640.80;33070 B08640.81;24621 B086\
    40.82;25301 B08640.83;27718 B08640.84;28905 B08640.85;27718 B08640.86;28905 B08640.87;32509 B0\
    8640.88;33070 B08640.89;34712 B08640.90;34858 B08640.91;35135 B08640.92;35452 B08640.93;35135 \
    B08640.94;35452 B08640.95;35577 B08640.96;35637 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07391 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-499295) 67108864, degreeTerms% "07391 1;07394 -\
    1;17303 -1;17513 -1;20199 -2;20356 -2;23830 -1;23906 -1;25225 -2;25301 -2;28640 -4;28905 -4;32\
    943 -2;33070 -2;34826 -1;34858 -1;35391 -2;35452 -2;35604 -1;35637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07394 B08640.65;17303 B08640.98;17513 B08640.67;20199 B08640.99;20356 B08640.69;20199 B08\
      640.100;20356 B08640.71;23830 B08640.101;23906 B08640.73;25225 B08640.102;25301 B08640.7\
      5;28640 B08640.103;28905 B08640.77;28640 B08640.104;28905 B08640.79;32943 B08640.105;330\
      70 B08640.81;25225 B08640.106;25301 B08640.83;28640 B08640.107;28905 B08640.85;28640 B08\
      640.108;28905 B08640.87;32943 B08640.109;33070 B08640.89;34826 B08640.110;34858 B08640.9\
      1;35391 B08640.111;35452 B08640.93;35391 B08640.112;35452 B08640.95;35604 B08640.113;356\
      37 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07391 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-756913) 67108864, degreeTerms% "07391 1;07393 -\
    1;19434 -1;19938 -1;20199 -1;20356 -1;23567 -1;23607 -1;23830 -1;23906 -1;27605 -2;27718 -2;28\
    640 -2;28905 -2;32403 -2;32509 -2;32943 -2;33070 -2;35084 -1;35135 -1;35391 -1;35452 -1;35532 \
    -1;35577 -1;35604 -1;35637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07393 B08640.114;19434 B08640.115;19938 B08640.68;20199 B08640.99;20356 B08640.69;23567 B08640\
    .116;23607 B08640.72;23830 B08640.101;23906 B08640.73;27605 B08640.117;27718 B08640.76;28640 B\
    08640.103;28905 B08640.77;32403 B08640.118;32509 B08640.80;32943 B08640.105;33070 B08640.81;27\
    605 B08640.119;27718 B08640.84;28640 B08640.107;28905 B08640.85;32403 B08640.120;32509 B08640.\
    88;32943 B08640.109;33070 B08640.89;35084 B08640.121;35135 B08640.92;35391 B08640.111;35452 B0\
    8640.93;35532 B08640.122;35577 B08640.96;35604 B08640.113;35637 B08640.97"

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
noncomputable def row3 : WeightedRow := ⟨mkRat (-756913) 67108864, degreeTerms% "07391 1;07393 -\
    1;19434 -1;19938 -1;20199 -1;20356 -1;23567 -1;23607 -1;23830 -1;23906 -1;27605 -2;27718 -2;28\
    640 -2;28905 -2;32403 -2;32509 -2;32943 -2;33070 -2;35084 -1;35135 -1;35391 -1;35452 -1;35532 \
    -1;35577 -1;35604 -1;35637 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07391 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-135733) 33554432, degreeTerms% "07391 1;07392 -\
    1;24188 -1;24621 -1;25225 -1;25301 -1;27605 -2;27718 -2;28640 -2;28905 -2;32403 -1;32509 -1;32\
    943 -1;33070 -1;32535 -1;34712 -1;34826 -1;34858 -1;35084 -2;35135 -2;35391 -2;35452 -2;35532 \
    -1;35577 -1;35604 -1;35637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07392 B08640.123;24188 B08640.124;24621 B08640.74;25225 B08640.102;25301 B08640.75;27605 B0864\
    0.117;27718 B08640.76;28640 B08640.103;28905 B08640.77;27605 B08640.125;27718 B08640.78;28640 \
    B08640.104;28905 B08640.79;32403 B08640.118;32509 B08640.80;32943 B08640.105;33070 B08640.81;3\
    2535 B08640.126;34712 B08640.90;34826 B08640.110;34858 B08640.91;35084 B08640.121;35135 B08640\
    .92;35391 B08640.111;35452 B08640.93;35084 B08640.127;35135 B08640.94;35391 B08640.112;35452 B\
    08640.95;35532 B08640.122;35577 B08640.96;35604 B08640.113;35637 B08640.97"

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
noncomputable def row5 : WeightedRow := ⟨mkRat (-135733) 33554432, degreeTerms% "07391 1;07392 -\
    1;24188 -1;24621 -1;25225 -1;25301 -1;27605 -2;27718 -2;28640 -2;28905 -2;32403 -1;32509 -1;32\
    943 -1;33070 -1;32535 -1;34712 -1;34826 -1;34858 -1;35084 -2;35135 -2;35391 -2;35452 -2;35532 \
    -1;35577 -1;35604 -1;35637 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07396 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1076825) 67108864, degreeTerms% "07396 1;07401 \
    -1;16857 -1;17514 -1;19939 -2;20358 -2;23608 -1;23908 -1;24622 -1;25302 -1;27720 -2;28907 -2;3\
    2512 -1;33073 -1;24625 -1;25305 -1;27723 -2;28911 -2;32516 -1;33077 -1;34714 -1;34861 -1;3513\
    6 -2;35453 -2;35578 -1;35638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07401 B08640.65;16857 B08640.66;17514 B08640.67;19939 B08640.68;20358 B08640.69;19939 B08640.7\
    0;20358 B08640.71;23608 B08640.72;23908 B08640.73;24622 B08640.74;25302 B08640.75;27720 B08640\
    .76;28907 B08640.77;27720 B08640.78;28907 B08640.79;32512 B08640.80;33073 B08640.81;24625 B086\
    40.82;25305 B08640.83;27723 B08640.84;28911 B08640.85;27723 B08640.86;28911 B08640.87;32516 B0\
    8640.88;33077 B08640.89;34714 B08640.130;34861 B08640.91;35136 B08640.92;35453 B08640.93;3513\
    6 B08640.94;35453 B08640.95;35578 B08640.96;35638 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07396 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-768827) 33554432, degreeTerms% "07396 1;07400 -\
    1;17308 -1;17514 -1;20201 -2;20358 -2;23832 -1;23908 -1;25226 -1;25302 -1;28642 -2;28907 -2;32\
    946 -1;33073 -1;25233 -1;25305 -1;28646 -2;28911 -2;32950 -1;33077 -1;34829 -1;34861 -1;35392 \
    -2;35453 -2;35605 -1;35638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07400 B08640.65;17308 B08640.98;17514 B08640.67;20201 B08640.99;20358 B08640.69;20201 B08\
      640.100;20358 B08640.71;23832 B08640.101;23908 B08640.73;25226 B08640.102;25302 B08640.7\
      5;28642 B08640.103;28907 B08640.77;28642 B08640.104;28907 B08640.79;32946 B08640.105;330\
      73 B08640.81;25233 B08640.106;25305 B08640.83;28646 B08640.107;28911 B08640.85;28646 B08\
      640.108;28911 B08640.87;32950 B08640.109;33077 B08640.89;34829 B08640.110;34861 B08640.9\
      1;35392 B08640.111;35453 B08640.93;35392 B08640.112;35453 B08640.95;35605 B08640.113;356\
      38 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07396 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-661321) 33554432, degreeTerms% "07396 1;07399 -\
    1;19416 -1;19939 -1;20201 -1;20358 -1;23568 -1;23608 -1;23832 -1;23908 -1;27601 -1;27720 -1;28\
    642 -1;28907 -1;32406 -1;32512 -1;32946 -1;33073 -1;27602 -1;27723 -1;28646 -1;28911 -1;32410 \
    -1;32516 -1;32950 -1;33077 -1;35085 -1;35136 -1;35392 -1;35453 -1;35533 -1;35578 -1;35605 -1;3\
    5638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07399 B08640.114;19416 B08640.115;19939 B08640.68;20201 B08640.99;20358 B08640.69;23568 B08640\
    .116;23608 B08640.72;23832 B08640.101;23908 B08640.73;27601 B08640.117;27720 B08640.76;28642 B\
    08640.103;28907 B08640.77;32406 B08640.118;32512 B08640.80;32946 B08640.105;33073 B08640.81;27\
    602 B08640.119;27723 B08640.84;28646 B08640.107;28911 B08640.85;32410 B08640.120;32516 B08640.\
    88;32950 B08640.109;33077 B08640.89;35085 B08640.121;35136 B08640.92;35392 B08640.111;35453 B0\
    8640.93;35533 B08640.122;35578 B08640.96;35605 B08640.113;35638 B08640.97"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-661321) 33554432, degreeTerms% "07396 1;07399 -\
    1;19416 -1;19939 -1;20201 -1;20358 -1;23568 -1;23608 -1;23832 -1;23908 -1;27601 -1;27720 -1;28\
    642 -1;28907 -1;32406 -1;32512 -1;32946 -1;33073 -1;27602 -1;27723 -1;28646 -1;28911 -1;32410 \
    -1;32516 -1;32950 -1;33077 -1;35085 -1;35136 -1;35392 -1;35453 -1;35533 -1;35578 -1;35605 -1;3\
    5638 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07396 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-633003) 67108864, degreeTerms% "07396 1;07398 \
    -1;24189 -1;24622 -1;25226 -1;25302 -1;27601 -2;27720 -2;28642 -2;28907 -2;32406 -1;32512 -1;3\
    2946 -1;33073 -1;32539 -1;34714 -1;34829 -1;34861 -1;35085 -2;35136 -2;35392 -2;35453 -2;3553\
    3 -1;35578 -1;35605 -1;35638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07398 B08640.65;24189 B08640.124;24622 B08640.74;25226 B08640.102;25302 B08640.75;27601 B08640\
    .117;27720 B08640.76;28642 B08640.103;28907 B08640.77;27601 B08640.125;27720 B08640.78;28642 B\
    08640.104;28907 B08640.79;32406 B08640.118;32512 B08640.80;32946 B08640.105;33073 B08640.81;32\
    539 B08640.126;34714 B08640.130;34829 B08640.110;34861 B08640.91;35085 B08640.121;35136 B08640\
    .92;35392 B08640.111;35453 B08640.93;35085 B08640.127;35136 B08640.94;35392 B08640.112;35453 B\
    08640.95;35533 B08640.122;35578 B08640.96;35605 B08640.113;35638 B08640.97"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07396 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1194643) 67108864, degreeTerms% "07396 1;0\
    7397 -1;24210 -1;24625 -1;25233 -1;25305 -1;27602 -2;27723 -2;28646 -2;28911 -2;32410 -1;3\
    2516 -1;32950 -1;33077 -1;32539 -1;34714 -1;34829 -1;34861 -1;35085 -2;35136 -2;35392 -2;3\
    5453 -2;35533 -1;35578 -1;35605 -1;35638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07397 B08640.65;24210 B08640.131;24625 B08640.82;25233 B08640.106;25305 B08640.83;27602 B08640\
    .119;27723 B08640.84;28646 B08640.107;28911 B08640.85;27602 B08640.129;27723 B08640.86;28646 B\
    08640.108;28911 B08640.87;32410 B08640.120;32516 B08640.88;32950 B08640.109;33077 B08640.89;32\
    539 B08640.126;34714 B08640.130;34829 B08640.110;34861 B08640.91;35085 B08640.121;35136 B08640\
    .92;35392 B08640.111;35453 B08640.93;35085 B08640.127;35136 B08640.94;35392 B08640.112;35453 B\
    08640.95;35533 B08640.122;35578 B08640.96;35605 B08640.113;35638 B08640.97"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07402 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1211043) 67108864, degreeTerms% "07402 1;0\
    7406 -1;16858 -1;17515 -1;19937 -2;20361 -2;23609 -1;23912 -1;24626 -2;25307 -2;27722 -4;2\
    8916 -4;32523 -2;33084 -2;34715 -1;34862 -1;35137 -2;35454 -2;35579 -1;35639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07406 B08640.65;16858 B08640.66;17515 B08640.67;19937 B08640.132;20361 B08640.69;19937 B0\
      8640.135;20361 B08640.71;23609 B08640.72;23912 B08640.73;24626 B08640.74;25307 B08640.75\
      \x3b27722 B08640.133;28916 B08640.77;27722 B08640.136;28916 B08640.79;32523 B08640.80;33\
      084 B08640.81;24626 B08640.82;25307 B08640.83;27722 B08640.134;28916 B08640.85;27722 B08\
      640.137;28916 B08640.87;32523 B08640.88;33084 B08640.89;34715 B08640.130;34862 B08640.91\
      \x3b35137 B08640.92;35454 B08640.93;35137 B08640.94;35454 B08640.95;35579 B08640.96;3563\
      9 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07402 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-79853) 16777216, degreeTerms% "07402 1;07405 -\
    1;17320 -1;17515 -1;20204 -2;20361 -2;23836 -1;23912 -1;25235 -2;25307 -2;28651 -4;28916 -4;32\
    957 -2;33084 -2;34833 -1;34862 -1;35393 -2;35454 -2;35606 -1;35639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07405 B08640.65;17320 B08640.98;17515 B08640.67;20204 B08640.99;20361 B08640.69;20204 B08\
      640.100;20361 B08640.71;23836 B08640.101;23912 B08640.73;25235 B08640.102;25307 B08640.7\
      5;28651 B08640.103;28916 B08640.77;28651 B08640.104;28916 B08640.79;32957 B08640.105;330\
      84 B08640.81;25235 B08640.106;25307 B08640.83;28651 B08640.107;28916 B08640.85;28651 B08\
      640.108;28916 B08640.87;32957 B08640.109;33084 B08640.89;34833 B08640.110;34862 B08640.9\
      1;35393 B08640.111;35454 B08640.93;35393 B08640.112;35454 B08640.95;35606 B08640.113;356\
      39 B08640.97"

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
  DegreeReuse.fromVerified 4 ⟨927, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07402 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-277397) 67108864, degreeTerms% "07402 1;07404 \
    -1;19411 -1;19937 -1;20204 -1;20361 -1;23570 -1;23609 -1;23836 -1;23912 -1;27600 -2;27722 -2;2\
    8651 -2;28916 -2;32417 -2;32523 -2;32957 -2;33084 -2;35086 -1;35137 -1;35393 -1;35454 -1;3553\
    4 -1;35579 -1;35606 -1;35639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07404 B08640.114;19411 B08640.115;19937 B08640.132;20204 B08640.99;20361 B08640.69;23570 \
      B08640.116;23609 B08640.72;23836 B08640.101;23912 B08640.73;27600 B08640.117;27722 B0864\
      0.133;28651 B08640.103;28916 B08640.77;32417 B08640.118;32523 B08640.80;32957 B08640.105\
      \x3b33084 B08640.81;27600 B08640.119;27722 B08640.134;28651 B08640.107;28916 B08640.85;3\
      2417 B08640.120;32523 B08640.88;32957 B08640.109;33084 B08640.89;35086 B08640.121;35137 \
      B08640.92;35393 B08640.111;35454 B08640.93;35534 B08640.122;35579 B08640.96;35606 B08640\
      .113;35639 B08640.97"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-277397) 67108864, degreeTerms% "07402 1;07404 \
    -1;19411 -1;19937 -1;20204 -1;20361 -1;23570 -1;23609 -1;23836 -1;23912 -1;27600 -2;27722 -2;2\
    8651 -2;28916 -2;32417 -2;32523 -2;32957 -2;33084 -2;35086 -1;35137 -1;35393 -1;35454 -1;3553\
    4 -1;35579 -1;35606 -1;35639 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08752
end
end

/- ENReplay.Batches.Degree.B0137 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08768


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07402 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-582085) 67108864, degreeTerms% "07402 1;07403 -\
    1;24211 -1;24626 -1;25235 -1;25307 -1;27600 -2;27722 -2;28651 -2;28916 -2;32417 -1;32523 -1;32\
    957 -1;33084 -1;32551 -1;34715 -1;34833 -1;34862 -1;35086 -2;35137 -2;35393 -2;35454 -2;35534 \
    -1;35579 -1;35606 -1;35639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07403 B08640.123;24211 B08640.124;24626 B08640.74;25235 B08640.102;25307 B08640.75;27600 \
      B08640.117;27722 B08640.133;28651 B08640.103;28916 B08640.77;27600 B08640.125;27722 B086\
      40.136;28651 B08640.104;28916 B08640.79;32417 B08640.118;32523 B08640.80;32957 B08640.10\
      5;33084 B08640.81;32551 B08640.126;34715 B08640.130;34833 B08640.110;34862 B08640.91;350\
      86 B08640.121;35137 B08640.92;35393 B08640.111;35454 B08640.93;35086 B08640.127;35137 B0\
      8640.94;35393 B08640.112;35454 B08640.95;35534 B08640.122;35579 B08640.96;35606 B08640.1\
      13;35639 B08640.97"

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

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-582085) 67108864, degreeTerms% "07402 1;07403 -\
    1;24211 -1;24626 -1;25235 -1;25307 -1;27600 -2;27722 -2;28651 -2;28916 -2;32417 -1;32523 -1;32\
    957 -1;33084 -1;32551 -1;34715 -1;34833 -1;34862 -1;35086 -2;35137 -2;35393 -2;35454 -2;35534 \
    -1;35579 -1;35606 -1;35639 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (7144177) 67108864, degreeTerms% "01698 1;01707 -\
    1;04321 -1;04450 -1;07714 -1;08070 -1;07783 -2;08109 -2;11118 -2;11528 -2;11171 -1;11578 -1;11\
    789 -1;11884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01707 B08640.141;04321 B08640.142;04450 B08640.143;07714 B08640.144;08070 B08640.145;07783 B08\
    640.146;08109 B08640.147;11118 B08640.148;11528 B08640.149;07783 B08640.150;08109 B08640.151;1\
    1118 B08640.152;11528 B08640.153;11171 B08640.154;11578 B08640.155;11789 B08640.156;11884 B086\
    40.157"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-913481) 16777216, degreeTerms% "01698 1;01703 -\
    1;04363 -1;04450 -1;07825 -1;08070 -1;07843 -2;08109 -2;11199 -2;11528 -2;11231 -1;11578 -1;11\
    824 -1;11884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01703 B08640.141;04363 B08640.158;04450 B08640.143;07825 B08640.159;08070 B08640.145;07843 B08\
    640.160;08109 B08640.147;11199 B08640.161;11528 B08640.149;07843 B08640.162;08109 B08640.151;1\
    1199 B08640.163;11528 B08640.153;11231 B08640.164;11578 B08640.155;11824 B08640.165;11884 B086\
    40.157"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2464953) 33554432, degreeTerms% "01698 1;01700 \
    -1;07410 -1;07714 -1;07825 -1;08070 -1;10932 -2;11118 -2;11199 -2;11528 -2;11763 -1;11789 -1;1\
    1824 -1;11884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01700 B08640.141;07410 B08640.166;07714 B08640.144;07825 B08640.159;08070 B08640.145;10932 B08\
    640.167;11118 B08640.148;11199 B08640.161;11528 B08640.149;10932 B08640.168;11118 B08640.152;1\
    1199 B08640.163;11528 B08640.153;11763 B08640.169;11789 B08640.156;11824 B08640.165;11884 B086\
    40.157"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-193061) 67108864, degreeTerms% "01698 1;01699 -\
    1;07440 -1;07783 -1;07843 -1;08109 -1;10932 -1;11118 -1;11199 -1;11528 -1;10957 -1;11171 -1;11\
    231 -1;11578 -1;11763 -1;11789 -1;11824 -1;11884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01699 B08640.170;07440 B08640.171;07783 B08640.146;07843 B08640.160;08109 B08640.147;10932 B08\
    640.167;11118 B08640.148;11199 B08640.161;11528 B08640.149;10957 B08640.172;11171 B08640.154;1\
    1231 B08640.164;11578 B08640.155;11763 B08640.169;11789 B08640.156;11824 B08640.165;11884 B086\
    40.157"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-193061) 67108864, degreeTerms% "01698 1;01699 -\
    1;07440 -1;07783 -1;07843 -1;08109 -1;10932 -1;11118 -1;11199 -1;11528 -1;10957 -1;11171 -1;11\
    231 -1;11578 -1;11763 -1;11789 -1;11824 -1;11884 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (381729) 67108864, degreeTerms% "07407 1;0741\
    2 -1;17056 -1;17516 -1;18986 -1;20362 -1;20205 -1;20656 -1;23689 -1;23913 -1;24756 -2;2531\
    0 -2;26106 -2;28919 -2;29709 -2;29915 -2;33172 -2;33843 -2;30485 -1;35146 -1;30631 -1;3566\
    0 -1;35708 -1;35746 -1;35807 -1;35852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07412 B08640.173;17056 B08640.174;17516 B08640.175;18986 B08640.176;20362 B08640.177;20205 B08\
    640.178;20656 B08640.179;23689 B08640.180;23913 B08640.181;24756 B08640.182;25310 B08640.183;2\
    6106 B08640.184;28919 B08640.185;29709 B08640.186;29915 B08640.187;33172 B08640.188;33843 B086\
    40.189;24756 B08640.190;25310 B08640.191;26106 B08640.192;28919 B08640.193;29709 B08640.194;29\
    915 B08640.195;33172 B08640.196;33843 B08640.197;30485 B08640.198;35146 B08640.199;30631 B0864\
    0.200;35660 B08640.201;35708 B08640.202;35746 B08640.203;35807 B08640.204;35852 B08640.205"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1310337) 16777216, degreeTerms% "07407 1;07411 \
    -1;17073 -1;17516 -1;18993 -1;20362 -1;20225 -1;20656 -1;23712 -1;23913 -1;24786 -2;25310 -2;2\
    6116 -2;28919 -2;29733 -2;29915 -2;33199 -2;33843 -2;30492 -1;35146 -1;30639 -1;35660 -1;3571\
    9 -1;35746 -1;35818 -1;35852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07411 B08640.173;17073 B08640.206;17516 B08640.175;18993 B08640.207;20362 B08640.177;20225 B08\
    640.208;20656 B08640.179;23712 B08640.209;23913 B08640.181;24786 B08640.210;25310 B08640.183;2\
    6116 B08640.211;28919 B08640.185;29733 B08640.212;29915 B08640.187;33199 B08640.213;33843 B086\
    40.189;24786 B08640.214;25310 B08640.191;26116 B08640.215;28919 B08640.193;29733 B08640.216;29\
    915 B08640.195;33199 B08640.217;33843 B08640.197;30492 B08640.218;35146 B08640.199;30639 B0864\
    0.219;35660 B08640.201;35719 B08640.220;35746 B08640.203;35818 B08640.221;35852 B08640.205"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2950045968590316679310688059566503665)
    48576533260022579878717058408018608128, degreeTerms%
    "07407 1;07410 -1;17667 -1;18986 -1;18993 -1;20362 -1;23611 -1;23689 -1;23712 -1;23913 -1;\
      19198 -2;26106 -2;26116 -2;28919 -2;33085 -2;33172 -2;33199 -2;33843 -2;20882 -1;30631 -\
      1;30639 -1;35660 -1;35766 -1;35807 -1;35818 -1;35852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07410 B08640.173;17667 B08640.222;18986 B08640.176;18993 B08640.207;20362 B08640.177;23611 B08\
    640.223;23689 B08640.180;23712 B08640.209;23913 B08640.181;19198 B08640.224;26106 B08640.184;2\
    6116 B08640.211;28919 B08640.185;33085 B08640.225;33172 B08640.188;33199 B08640.213;33843 B086\
    40.189;19198 B08640.226;26106 B08640.192;26116 B08640.215;28919 B08640.193;33085 B08640.227;33\
    172 B08640.196;33199 B08640.217;33843 B08640.197;20882 B08640.228;30631 B08640.200;30639 B0864\
    0.219;35660 B08640.201;35766 B08640.229;35807 B08640.204;35818 B08640.221;35852 B08640.205"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (27493530663838006390765978938811273)
    3469752375715898562765504172001329152, degreeTerms%
    "07407 1;07409 -1;19998 -1;20205 -1;20225 -1;20656 -1;23611 -1;23689 -1;23712 -1;23913 -1;\
      29660 -2;29709 -2;29733 -2;29915 -2;33085 -2;33172 -2;33199 -2;33843 -2;35676 -1;35708 -\
      1;35719 -1;35746 -1;35766 -1;35807 -1;35818 -1;35852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07409 B08640.173;19998 B08640.230;20205 B08640.178;20225 B08640.208;20656 B08640.179;23611 B08\
    640.223;23689 B08640.180;23712 B08640.209;23913 B08640.181;29660 B08640.231;29709 B08640.186;2\
    9733 B08640.212;29915 B08640.187;33085 B08640.225;33172 B08640.188;33199 B08640.213;33843 B086\
    40.189;29660 B08640.232;29709 B08640.194;29733 B08640.216;29915 B08640.195;33085 B08640.227;33\
    172 B08640.196;33199 B08640.217;33843 B08640.197;35676 B08640.233;35708 B08640.202;35719 B0864\
    0.220;35746 B08640.203;35766 B08640.229;35807 B08640.204;35818 B08640.221;35852 B08640.205"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1175157) 67108864, degreeTerms% "07407 1;0\
    7408 -1;18829 -1;24756 -1;24786 -1;25310 -1;19198 -1;26106 -1;26116 -1;28919 -1;29660 -1;2\
    9709 -1;29733 -1;29915 -1;33085 -1;33172 -1;33199 -1;33843 -1;20806 -1;30485 -1;30492 -1;3\
    5146 -1;20882 -1;30631 -1;30639 -1;35660 -1;35676 -1;35708 -1;35719 -1;35746 -1;35766 -1;3\
    5807 -1;35818 -1;35852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07408 B08640.234;18829 B08640.235;24756 B08640.182;24786 B08640.210;25310 B08640.183;19198 B08\
    640.224;26106 B08640.184;26116 B08640.211;28919 B08640.185;29660 B08640.231;29709 B08640.186;2\
    9733 B08640.212;29915 B08640.187;33085 B08640.225;33172 B08640.188;33199 B08640.213;33843 B086\
    40.189;20806 B08640.236;30485 B08640.198;30492 B08640.218;35146 B08640.199;20882 B08640.228;30\
    631 B08640.200;30639 B08640.219;35660 B08640.201;35676 B08640.233;35708 B08640.202;35719 B0864\
    0.220;35746 B08640.203;35766 B08640.229;35807 B08640.204;35818 B08640.221;35852 B08640.205"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1175157) 67108864, degreeTerms% "07407 1;0\
    7408 -1;18829 -1;24756 -1;24786 -1;25310 -1;19198 -1;26106 -1;26116 -1;28919 -1;29660 -1;2\
    9709 -1;29733 -1;29915 -1;33085 -1;33172 -1;33199 -1;33843 -1;20806 -1;30485 -1;30492 -1;3\
    5146 -1;20882 -1;30631 -1;30639 -1;35660 -1;35676 -1;35708 -1;35719 -1;35746 -1;35766 -1;3\
    5807 -1;35818 -1;35852 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1610817) 16777216, degreeTerms% "01713 1;01723 \
    -1;04327 -1;04455 -1;07727 -1;08082 -1;07725 -1;08080 -1;11124 -1;11534 -1;07789 -1;08114 -1;1\
    1131 -1;11541 -1;11129 -1;11539 -1;11795 -1;11890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01723 B08640.141;04327 B08640.142;04455 B08640.143;07725 B08640.144;08080 B08640.145;07727 B08\
    640.146;08082 B08640.147;11124 B08640.148;11534 B08640.149;07789 B08640.150;08114 B08640.151;1\
    1129 B08640.152;11539 B08640.153;11131 B08640.154;11541 B08640.155;11795 B08640.156;11890 B086\
    40.157"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2434507) 67108864, degreeTerms% "01713 1;0\
    1719 -1;04369 -1;04455 -1;07832 -1;08082 -1;07830 -1;08080 -1;11205 -1;11534 -1;07849 -1;0\
    8114 -1;11212 -1;11541 -1;11210 -1;11539 -1;11829 -1;11890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01719 B08640.141;04369 B08640.158;04455 B08640.143;07830 B08640.159;08080 B08640.145;07832 B08\
    640.160;08082 B08640.147;11205 B08640.161;11534 B08640.149;07849 B08640.162;08114 B08640.151;1\
    1210 B08640.163;11539 B08640.153;11212 B08640.164;11541 B08640.155;11829 B08640.165;11890 B086\
    40.157"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-222367) 4194304, degreeTerms% "01713 1;01715 -\
    1;07417 -1;07727 -1;07832 -1;08082 -1;10935 -1;11124 -1;11205 -1;11534 -1;10942 -1;11131 -1;11\
    212 -1;11541 -1;11766 -1;11795 -1;11829 -1;11890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01715 B08640.141;07417 B08640.171;07727 B08640.146;07832 B08640.160;08082 B08640.147;10935 B08\
    640.167;11124 B08640.148;11205 B08640.161;11534 B08640.149;10942 B08640.172;11131 B08640.154;1\
    1212 B08640.164;11541 B08640.155;11766 B08640.169;11795 B08640.156;11829 B08640.165;11890 B086\
    40.157"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08784


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1383093) 67108864, degreeTerms% "01713 1;01716 \
    -1;07415 -1;07725 -1;07830 -1;08080 -1;10935 -1;11124 -1;11205 -1;11534 -1;10940 -1;11129 -1;1\
    1210 -1;11539 -1;11766 -1;11795 -1;11829 -1;11890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01716 B08640.141;07415 B08640.166;07725 B08640.144;07830 B08640.159;08080 B08640.145;10935 B08\
    640.167;11124 B08640.148;11205 B08640.161;11534 B08640.149;10940 B08640.168;11129 B08640.152;1\
    1210 B08640.163;11539 B08640.153;11766 B08640.169;11795 B08640.156;11829 B08640.165;11890 B086\
    40.157"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (449821) 67108864, degreeTerms% "01713 1;0171\
    4 -1;07446 -1;07789 -1;07849 -1;08114 -1;10942 -1;11131 -1;11212 -1;11541 -1;10940 -1;1112\
    9 -1;11210 -1;11539 -1;11766 -1;11795 -1;11829 -1;11890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01714 B08640.141;07446 B08640.237;07789 B08640.150;07849 B08640.162;08114 B08640.151;10940 B08\
    640.168;11129 B08640.152;11210 B08640.163;11539 B08640.153;10942 B08640.172;11131 B08640.154;1\
    1212 B08640.164;11541 B08640.155;11766 B08640.169;11795 B08640.156;11829 B08640.165;11890 B086\
    40.157"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2142603) 67108864, degreeTerms% "07413 1;07\
    419 -1;17057 -1;17517 -1;18990 -1;20364 -1;20207 -1;20658 -1;23691 -1;23915 -1;24757 -1;25\
    311 -1;26110 -1;28921 -1;29710 -1;29916 -1;33173 -1;33844 -1;24759 -1;25312 -1;26111 -1;28\
    922 -1;29711 -1;29917 -1;33174 -1;33845 -1;30488 -1;35147 -1;30635 -1;35661 -1;35709 -1;35\
    747 -1;35808 -1;35853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07419 B08640.173;17057 B08640.174;17517 B08640.175;18990 B08640.176;20364 B08640.177;20207 B08\
    640.178;20658 B08640.179;23691 B08640.180;23915 B08640.181;24757 B08640.182;25311 B08640.183;2\
    6110 B08640.184;28921 B08640.185;29710 B08640.186;29916 B08640.187;33173 B08640.188;33844 B086\
    40.189;24759 B08640.190;25312 B08640.191;26111 B08640.192;28922 B08640.193;29711 B08640.194;29\
    917 B08640.195;33174 B08640.196;33845 B08640.197;30488 B08640.198;35147 B08640.199;30635 B0864\
    0.200;35661 B08640.201;35709 B08640.202;35747 B08640.203;35808 B08640.204;35853 B08640.205"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-431621) 33554432, degreeTerms% "07413 1;07418 -\
    1;17074 -1;17517 -1;18998 -1;20364 -1;20226 -1;20658 -1;23713 -1;23915 -1;24787 -1;25311 -1;26\
    122 -1;28921 -1;29734 -1;29916 -1;33200 -1;33844 -1;24788 -1;25312 -1;26124 -1;28922 -1;29735 \
    -1;29917 -1;33201 -1;33845 -1;30496 -1;35147 -1;30642 -1;35661 -1;35720 -1;35747 -1;35819 -1;3\
    5853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07418 B08640.173;17074 B08640.206;17517 B08640.175;18998 B08640.207;20364 B08640.177;20226 B08\
    640.208;20658 B08640.179;23713 B08640.209;23915 B08640.181;24787 B08640.210;25311 B08640.183;2\
    6122 B08640.211;28921 B08640.185;29734 B08640.212;29916 B08640.187;33200 B08640.213;33844 B086\
    40.189;24788 B08640.214;25312 B08640.191;26124 B08640.215;28922 B08640.193;29735 B08640.216;29\
    917 B08640.195;33201 B08640.217;33845 B08640.197;30496 B08640.218;35147 B08640.199;30642 B0864\
    0.219;35661 B08640.201;35720 B08640.220;35747 B08640.203;35819 B08640.221;35853 B08640.205"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (5674372657570125208882196867587591)
    72168616321593328056608810185261056, degreeTerms%
    "07413 1;07417 -1;17670 -1;18990 -1;18998 -1;20364 -1;23612 -1;23691 -1;23713 -1;23915 -1;\
      19202 -1;26110 -1;26122 -1;28921 -1;33086 -1;33173 -1;33200 -1;33844 -1;19205 -1;26111 -\
      1;26124 -1;28922 -1;33087 -1;33174 -1;33201 -1;33845 -1;20885 -1;30635 -1;30642 -1;3566\
      1 -1;35769 -1;35808 -1;35819 -1;35853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07417 B08640.173;17670 B08640.222;18990 B08640.176;18998 B08640.207;20364 B08640.177;23612 B08\
    640.223;23691 B08640.180;23713 B08640.209;23915 B08640.181;19202 B08640.224;26110 B08640.184;2\
    6122 B08640.211;28921 B08640.185;33086 B08640.225;33173 B08640.188;33200 B08640.213;33844 B086\
    40.189;19205 B08640.226;26111 B08640.192;26124 B08640.215;28922 B08640.193;33087 B08640.227;33\
    174 B08640.196;33201 B08640.217;33845 B08640.197;20885 B08640.228;30635 B08640.200;30642 B0864\
    0.219;35661 B08640.201;35769 B08640.229;35808 B08640.204;35819 B08640.221;35853 B08640.205"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1990587215944993484835100786136823011)
    13856374333745918986868891555570122752, degreeTerms%
    "07413 1;07416 -1;19999 -1;20207 -1;20226 -1;20658 -1;23612 -1;23691 -1;23713 -1;23915 -1;\
      29661 -1;29710 -1;29734 -1;29916 -1;33086 -1;33173 -1;33200 -1;33844 -1;29662 -1;29711 -\
      1;29735 -1;29917 -1;33087 -1;33174 -1;33201 -1;33845 -1;35679 -1;35709 -1;35720 -1;3574\
      7 -1;35769 -1;35808 -1;35819 -1;35853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07416 B08640.173;19999 B08640.230;20207 B08640.178;20226 B08640.208;20658 B08640.179;23612 B08\
    640.223;23691 B08640.180;23713 B08640.209;23915 B08640.181;29661 B08640.238;29710 B08640.186;2\
    9734 B08640.212;29916 B08640.187;33086 B08640.225;33173 B08640.188;33200 B08640.213;33844 B086\
    40.189;29662 B08640.232;29711 B08640.194;29735 B08640.216;29917 B08640.195;33087 B08640.227;33\
    174 B08640.196;33201 B08640.217;33845 B08640.197;35679 B08640.233;35709 B08640.202;35720 B0864\
    0.220;35747 B08640.203;35769 B08640.229;35808 B08640.204;35819 B08640.221;35853 B08640.205"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (889761) 67108864, degreeTerms% "07413 1;0741\
    5 -1;18832 -1;24757 -1;24787 -1;25311 -1;19202 -1;26110 -1;26122 -1;28921 -1;29661 -1;2971\
    0 -1;29734 -1;29916 -1;33086 -1;33173 -1;33200 -1;33844 -1;20809 -1;30488 -1;30496 -1;3514\
    7 -1;20885 -1;30635 -1;30642 -1;35661 -1;35679 -1;35709 -1;35720 -1;35747 -1;35769 -1;3580\
    8 -1;35819 -1;35853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07415 B08640.173;18832 B08640.235;24757 B08640.182;24787 B08640.210;25311 B08640.183;19202 B08\
    640.224;26110 B08640.184;26122 B08640.211;28921 B08640.185;29661 B08640.238;29710 B08640.186;2\
    9734 B08640.212;29916 B08640.187;33086 B08640.225;33173 B08640.188;33200 B08640.213;33844 B086\
    40.189;20809 B08640.236;30488 B08640.198;30496 B08640.218;35147 B08640.199;20885 B08640.228;30\
    635 B08640.200;30642 B08640.219;35661 B08640.201;35679 B08640.233;35709 B08640.202;35720 B0864\
    0.220;35747 B08640.203;35769 B08640.229;35808 B08640.204;35819 B08640.221;35853 B08640.205"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1766625) 67108864, degreeTerms% "07413 1;07414 -\
    1;18835 -1;24759 -1;24788 -1;25312 -1;19205 -1;26111 -1;26124 -1;28922 -1;29662 -1;29711 -1;29\
    735 -1;29917 -1;33087 -1;33174 -1;33201 -1;33845 -1;20809 -1;30488 -1;30496 -1;35147 -1;20885 \
    -1;30635 -1;30642 -1;35661 -1;35679 -1;35709 -1;35720 -1;35747 -1;35769 -1;35808 -1;35819 -1;3\
    5853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07414 B08640.173;18835 B08640.239;24759 B08640.190;24788 B08640.214;25312 B08640.191;19205 B08\
    640.226;26111 B08640.192;26124 B08640.215;28922 B08640.193;29662 B08640.232;29711 B08640.194;2\
    9735 B08640.216;29917 B08640.195;33087 B08640.227;33174 B08640.196;33201 B08640.217;33845 B086\
    40.197;20809 B08640.236;30488 B08640.198;30496 B08640.218;35147 B08640.199;20885 B08640.228;30\
    635 B08640.200;30642 B08640.219;35661 B08640.201;35679 B08640.233;35709 B08640.202;35720 B0864\
    0.220;35747 B08640.203;35769 B08640.229;35808 B08640.204;35819 B08640.221;35853 B08640.205"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01730 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-107) 32768, degreeTerms% "01730 1;01735 -1;\
    04339 -1;04460 -1;07733 -1;08088 -1;07803 -2;08120 -2;11138 -2;11548 -2;11184 -1;11584 -1;\
    11811 -1;11896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01735 B08640.240;04339 B08640.142;04460 B08640.143;07733 B08640.144;08088 B08640.145;07803 B08\
    640.146;08120 B08640.147;11138 B08640.148;11548 B08640.149;07803 B08640.150;08120 B08640.151;1\
    1138 B08640.152;11548 B08640.153;11184 B08640.154;11584 B08640.155;11811 B08640.156;11896 B086\
    40.157"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-107) 32768, degreeTerms% "01730 1;01735 -1;\
    04339 -1;04460 -1;07733 -1;08088 -1;07803 -2;08120 -2;11138 -2;11548 -2;11184 -1;11584 -1;\
    11811 -1;11896 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01730 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3238011) 67108864, degreeTerms% "01730 1;0173\
    2 -1;07423 -1;07733 -2;08088 -1;10938 -2;11138 -4;11548 -2;11768 -1;11811 -2;11896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01732 B08640.141;07423 B08640.166;07733 B08640.144;07733 B08640.159;08088 B08640.145;10938 B08\
    640.241;11138 B08640.148;11138 B08640.161;11548 B08640.149;10938 B08640.242;11138 B08640.152;1\
    1138 B08640.163;11548 B08640.153;11768 B08640.243;11811 B08640.156;11811 B08640.165;11896 B086\
    40.157"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01730 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (103417) 67108864, degreeTerms% "01730 1;01731 -\
    1;07453 -1;07803 -2;08120 -1;10938 -1;11138 -2;11548 -1;10963 -1;11184 -2;11584 -1;11768 -1;11\
    811 -2;11896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01731 B08640.170;07453 B08640.171;07803 B08640.146;07803 B08640.160;08120 B08640.147;10938 B08\
    640.241;11138 B08640.148;11138 B08640.161;11548 B08640.149;10963 B08640.172;11184 B08640.154;1\
    1184 B08640.164;11584 B08640.155;11768 B08640.243;11811 B08640.156;11811 B08640.165;11896 B086\
    40.157"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (103417) 67108864, degreeTerms% "01730 1;01731 -\
    1;07453 -1;07803 -2;08120 -1;10938 -1;11138 -2;11548 -1;10963 -1;11184 -2;11584 -1;11768 -1;11\
    811 -2;11896 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-105378912607421984098598058392686453)
    6928187166872959493434445777785061376, degreeTerms%
    "07420 1;07424 -1;17059 -1;17518 -1;18987 -1;20365 -1;20208 -1;20659 -1;23692 -1;23916 -1;\
      24760 -2;25313 -2;26107 -2;28923 -2;29712 -2;29918 -2;33175 -2;33846 -2;30486 -1;35148 -\
      1;30633 -1;35662 -1;35710 -1;35748 -1;35809 -1;35854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07424 B08640.244;17059 B08640.174;17518 B08640.175;18987 B08640.176;20365 B08640.177;20208 B08\
    640.178;20659 B08640.179;23692 B08640.180;23916 B08640.181;24760 B08640.182;25313 B08640.183;2\
    6107 B08640.184;28923 B08640.185;29712 B08640.186;29918 B08640.187;33175 B08640.188;33846 B086\
    40.189;24760 B08640.190;25313 B08640.191;26107 B08640.192;28923 B08640.193;29712 B08640.194;29\
    918 B08640.195;33175 B08640.196;33846 B08640.197;30486 B08640.198;35148 B08640.199;30633 B0864\
    0.200;35662 B08640.201;35710 B08640.202;35748 B08640.203;35809 B08640.204;35854 B08640.205"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1020737) 67108864, degreeTerms% "07420 1;0\
    7424 -1;17059 -1;17518 -1;18987 -1;20365 -1;20208 -1;20659 -1;23692 -1;23916 -1;24760 -2;2\
    5313 -2;26107 -2;28923 -2;29712 -2;29918 -2;33175 -2;33846 -2;30486 -1;35148 -1;30633 -1;3\
    5662 -1;35710 -1;35748 -1;35809 -1;35854 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (24533790496744580331539111980277603)
    1154697861145493248905740962964176896, degreeTerms%
    "07420 1;07423 -1;17668 -1;18987 -2;20365 -1;23613 -1;23692 -2;23916 -1;19199 -2;26107 -4;2892\
    3 -2;33088 -2;33175 -4;33846 -2;20883 -1;30633 -2;35662 -1;35767 -1;35809 -2;35854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07423 B08640.173;17668 B08640.222;18987 B08640.176;18987 B08640.207;20365 B08640.177;23613 B08\
    640.223;23692 B08640.180;23692 B08640.209;23916 B08640.181;19199 B08640.224;26107 B08640.184;2\
    6107 B08640.211;28923 B08640.185;33088 B08640.225;33175 B08640.188;33175 B08640.213;33846 B086\
    40.189;19199 B08640.226;26107 B08640.192;26107 B08640.215;28923 B08640.193;33088 B08640.227;33\
    175 B08640.196;33175 B08640.217;33846 B08640.197;20883 B08640.228;30633 B08640.200;30633 B0864\
    0.219;35662 B08640.201;35767 B08640.229;35809 B08640.204;35809 B08640.221;35854 B08640.205"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08800


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-189708922198169912237822891632832401)
    13856374333745918986868891555570122752, degreeTerms%
    "07420 1;07422 -1;20000 -1;20208 -2;20659 -1;23613 -1;23692 -2;23916 -1;29663 -2;29712 -4;2991\
    8 -2;33088 -2;33175 -4;33846 -2;35677 -1;35710 -2;35748 -1;35767 -1;35809 -2;35854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07422 B08640.173;20000 B08640.230;20208 B08640.178;20208 B08640.208;20659 B08640.179;23613 B08\
    640.223;23692 B08640.180;23692 B08640.209;23916 B08640.181;29663 B08640.231;29712 B08640.186;2\
    9712 B08640.212;29918 B08640.187;33088 B08640.225;33175 B08640.188;33175 B08640.213;33846 B086\
    40.189;29663 B08640.232;29712 B08640.194;29712 B08640.216;29918 B08640.195;33088 B08640.227;33\
    175 B08640.196;33175 B08640.217;33846 B08640.197;35677 B08640.233;35710 B08640.202;35710 B0864\
    0.220;35748 B08640.203;35767 B08640.229;35809 B08640.204;35809 B08640.221;35854 B08640.205"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-489180618627917735675076092637598675)
    13856374333745918986868891555570122752, degreeTerms%
    "07420 1;07421 -1;18830 -1;24760 -2;25313 -1;19199 -1;26107 -2;28923 -1;29663 -1;29712 -2;\
      29918 -1;33088 -1;33175 -2;33846 -1;20807 -1;30486 -2;35148 -1;20883 -1;30633 -2;35662 -\
      1;35677 -1;35710 -2;35748 -1;35767 -1;35809 -2;35854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07421 B08640.234;18830 B08640.235;24760 B08640.182;24760 B08640.210;25313 B08640.183;19199 B08\
    640.224;26107 B08640.184;26107 B08640.211;28923 B08640.185;29663 B08640.231;29712 B08640.186;2\
    9712 B08640.212;29918 B08640.187;33088 B08640.225;33175 B08640.188;33175 B08640.213;33846 B086\
    40.189;20807 B08640.236;30486 B08640.198;30486 B08640.218;35148 B08640.199;20883 B08640.228;30\
    633 B08640.200;30633 B08640.219;35662 B08640.201;35677 B08640.233;35710 B08640.202;35710 B0864\
    0.220;35748 B08640.203;35767 B08640.229;35809 B08640.204;35809 B08640.221;35854 B08640.205"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2369187) 67108864, degreeTerms% "07420 1;07421 \
    -1;18830 -1;24760 -2;25313 -1;19199 -1;26107 -2;28923 -1;29663 -1;29712 -2;29918 -1;33088 -1;3\
    3175 -2;33846 -1;20807 -1;30486 -2;35148 -1;20883 -1;30633 -2;35662 -1;35677 -1;35710 -2;3574\
    8 -1;35767 -1;35809 -2;35854 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (2851937) 67108864, degreeTerms% "01741 1;01747 -\
    1;04346 -1;04464 -1;07740 -1;08098 -1;07796 -1;08096 -1;11145 -1;11553 -1;07810 -1;08124 -1;11\
    152 -1;11559 -1;11177 -1;11557 -1;11818 -1;11901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01747 B08640.141;04346 B08640.245;04464 B08640.143;07796 B08640.159;08096 B08640.145;07740 B08\
    640.160;08098 B08640.246;11145 B08640.247;11553 B08640.149;07810 B08640.248;08124 B08640.151;1\
    1177 B08640.163;11557 B08640.153;11152 B08640.164;11559 B08640.249;11818 B08640.250;11901 B086\
    40.157"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-383283) 67108864, degreeTerms% "01741 1;01748 -\
    1;04345 -1;04464 -1;07798 -1;08098 -1;07738 -1;08096 -1;11144 -1;11553 -1;07809 -1;08124 -1;11\
    179 -1;11559 -1;11150 -1;11557 -1;11817 -1;11901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01748 B08640.251;04345 B08640.142;04464 B08640.143;07738 B08640.144;08096 B08640.145;07798 B08\
    640.146;08098 B08640.246;11144 B08640.148;11553 B08640.149;07809 B08640.150;08124 B08640.151;1\
    1150 B08640.152;11557 B08640.153;11179 B08640.154;11559 B08640.249;11817 B08640.156;11901 B086\
    40.157"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3467351) 33554432, degreeTerms% "01741 1;01743 \
    -1;07429 -1;07740 -1;07798 -1;08098 -1;10948 -1;11145 -1;11144 -1;11553 -1;10952 -1;11152 -1;1\
    1179 -1;11559 -1;11771 -1;11818 -1;11817 -1;11901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01743 B08640.141;07429 B08640.252;07798 B08640.146;07740 B08640.160;08098 B08640.246;10948 B08\
    640.167;11144 B08640.148;11145 B08640.247;11553 B08640.149;10952 B08640.253;11179 B08640.154;1\
    1152 B08640.164;11559 B08640.249;11771 B08640.169;11817 B08640.156;11818 B08640.250;11901 B086\
    40.157"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-218409) 67108864, degreeTerms% "01741 1;01744 -\
    1;07427 -1;07796 -1;07738 -1;08096 -1;10948 -1;11145 -1;11144 -1;11553 -1;10950 -1;11177 -1;11\
    150 -1;11557 -1;11771 -1;11818 -1;11817 -1;11901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01744 B08640.141;07427 B08640.166;07738 B08640.144;07796 B08640.159;08096 B08640.145;10948 B08\
    640.167;11144 B08640.148;11145 B08640.247;11553 B08640.149;10950 B08640.168;11150 B08640.152;1\
    1177 B08640.163;11557 B08640.153;11771 B08640.169;11817 B08640.156;11818 B08640.250;11901 B086\
    40.157"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-910453) 67108864, degreeTerms% "01741 1;01742 -\
    1;07458 -1;07810 -1;07809 -1;08124 -1;10952 -1;11152 -1;11179 -1;11559 -1;10950 -1;11177 -1;11\
    150 -1;11557 -1;11771 -1;11818 -1;11817 -1;11901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01742 B08640.141;07458 B08640.237;07809 B08640.150;07810 B08640.248;08124 B08640.151;10950 B08\
    640.168;11150 B08640.152;11177 B08640.163;11557 B08640.153;10952 B08640.253;11179 B08640.154;1\
    1152 B08640.164;11559 B08640.249;11771 B08640.169;11817 B08640.156;11818 B08640.250;11901 B086\
    40.157"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (984411778329532011585746360687)
    10141204801825835211973625643008, degreeTerms%
    "07425 1;07431 -1;17060 -1;17519 -1;18992 -1;20367 -1;20209 -1;20661 -1;23693 -1;23918 -1;\
      24761 -1;25314 -1;26113 -1;28925 -1;29713 -1;29919 -1;33176 -1;33847 -1;24762 -1;25315 -\
      1;26115 -1;28926 -1;29714 -1;29920 -1;33177 -1;33848 -1;30490 -1;35149 -1;30637 -1;3566\
      3 -1;35711 -1;35749 -1;35810 -1;35855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07431 B08640.173;17060 B08640.174;17519 B08640.175;18992 B08640.176;20367 B08640.177;20209 B08\
    640.178;20661 B08640.179;23693 B08640.180;23918 B08640.181;24761 B08640.182;25314 B08640.183;2\
    6113 B08640.184;28925 B08640.185;29713 B08640.186;29919 B08640.187;33176 B08640.188;33847 B086\
    40.189;24762 B08640.190;25315 B08640.191;26115 B08640.192;28926 B08640.193;29714 B08640.194;29\
    920 B08640.195;33177 B08640.196;33848 B08640.197;30490 B08640.198;35149 B08640.199;30637 B0864\
    0.200;35663 B08640.201;35711 B08640.202;35749 B08640.203;35810 B08640.204;35855 B08640.205"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-6872231) 67108864, degreeTerms% "07425 1;07\
    430 -1;17065 -1;17519 -1;18996 -1;20367 -1;20220 -1;20661 -1;23706 -1;23918 -1;24768 -1;25\
    314 -1;26119 -1;28925 -1;29720 -1;29919 -1;33184 -1;33847 -1;24781 -1;25315 -1;26120 -1;28\
    926 -1;29727 -1;29920 -1;33192 -1;33848 -1;30494 -1;35149 -1;30641 -1;35663 -1;35715 -1;35\
    749 -1;35814 -1;35855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07430 B08640.173;17065 B08640.206;17519 B08640.175;18996 B08640.207;20367 B08640.177;20220 B08\
    640.208;20661 B08640.179;23706 B08640.209;23918 B08640.181;24768 B08640.210;25314 B08640.183;2\
    6119 B08640.211;28925 B08640.185;29720 B08640.212;29919 B08640.187;33184 B08640.213;33847 B086\
    40.189;24781 B08640.214;25315 B08640.191;26120 B08640.215;28926 B08640.193;29727 B08640.216;29\
    920 B08640.195;33192 B08640.217;33848 B08640.197;30494 B08640.218;35149 B08640.199;30641 B0864\
    0.219;35663 B08640.201;35715 B08640.220;35749 B08640.203;35814 B08640.221;35855 B08640.205"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (13909001884941460301936767578889)
    141976867225561692967630759002112, degreeTerms%
    "07425 1;07429 -1;17671 -1;18992 -1;18996 -1;20367 -1;23614 -1;23693 -1;23706 -1;23918 -1;\
      19203 -1;26113 -1;26119 -1;28925 -1;33089 -1;33176 -1;33184 -1;33847 -1;19206 -1;26115 -\
      1;26120 -1;28926 -1;33090 -1;33177 -1;33192 -1;33848 -1;20886 -1;30637 -1;30641 -1;3566\
      3 -1;35770 -1;35810 -1;35814 -1;35855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07429 B08640.173;17671 B08640.222;18992 B08640.176;18996 B08640.207;20367 B08640.177;23614 B08\
    640.223;23693 B08640.180;23706 B08640.209;23918 B08640.181;19203 B08640.224;26113 B08640.184;2\
    6119 B08640.211;28925 B08640.185;33089 B08640.225;33176 B08640.188;33184 B08640.213;33847 B086\
    40.189;19206 B08640.226;26115 B08640.192;26120 B08640.215;28926 B08640.193;33090 B08640.227;33\
    177 B08640.196;33192 B08640.217;33848 B08640.197;20886 B08640.228;30637 B08640.200;30641 B0864\
    0.219;35663 B08640.201;35770 B08640.229;35810 B08640.204;35814 B08640.221;35855 B08640.205"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (77116835560605828755290873237)
    10141204801825835211973625643008, degreeTerms%
    "07425 1;07428 -1;20001 -1;20209 -1;20220 -1;20661 -1;23614 -1;23693 -1;23706 -1;23918 -1;\
      29664 -1;29713 -1;29720 -1;29919 -1;33089 -1;33176 -1;33184 -1;33847 -1;29665 -1;29714 -\
      1;29727 -1;29920 -1;33090 -1;33177 -1;33192 -1;33848 -1;35680 -1;35711 -1;35715 -1;3574\
      9 -1;35770 -1;35810 -1;35814 -1;35855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07428 B08640.173;20001 B08640.230;20209 B08640.178;20220 B08640.208;20661 B08640.179;23614 B08\
    640.223;23693 B08640.180;23706 B08640.209;23918 B08640.181;29664 B08640.231;29713 B08640.186;2\
    9720 B08640.212;29919 B08640.187;33089 B08640.225;33176 B08640.188;33184 B08640.213;33847 B086\
    40.189;29665 B08640.232;29714 B08640.194;29727 B08640.216;29920 B08640.195;33090 B08640.227;33\
    177 B08640.196;33192 B08640.217;33848 B08640.197;35680 B08640.233;35711 B08640.202;35715 B0864\
    0.220;35749 B08640.203;35770 B08640.229;35810 B08640.204;35814 B08640.221;35855 B08640.205"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-674043) 8388608, degreeTerms% "07425 1;07427 -\
    1;18833 -1;24761 -1;24768 -1;25314 -1;19203 -1;26113 -1;26119 -1;28925 -1;29664 -1;29713 -1;29\
    720 -1;29919 -1;33089 -1;33176 -1;33184 -1;33847 -1;20810 -1;30490 -1;30494 -1;35149 -1;20886 \
    -1;30637 -1;30641 -1;35663 -1;35680 -1;35711 -1;35715 -1;35749 -1;35770 -1;35810 -1;35814 -1;3\
    5855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07427 B08640.173;18833 B08640.235;24761 B08640.182;24768 B08640.210;25314 B08640.183;19203 B08\
    640.224;26113 B08640.184;26119 B08640.211;28925 B08640.185;29664 B08640.231;29713 B08640.186;2\
    9720 B08640.212;29919 B08640.187;33089 B08640.225;33176 B08640.188;33184 B08640.213;33847 B086\
    40.189;20810 B08640.236;30490 B08640.198;30494 B08640.218;35149 B08640.199;20886 B08640.228;30\
    637 B08640.200;30641 B08640.219;35663 B08640.201;35680 B08640.233;35711 B08640.202;35715 B0864\
    0.220;35749 B08640.203;35770 B08640.229;35810 B08640.204;35814 B08640.221;35855 B08640.205"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (872619) 67108864, degreeTerms% "07425 1;07426 -\
    1;18836 -1;24762 -1;24781 -1;25315 -1;19206 -1;26115 -1;26120 -1;28926 -1;29665 -1;29714 -1;29\
    727 -1;29920 -1;33090 -1;33177 -1;33192 -1;33848 -1;20810 -1;30490 -1;30494 -1;35149 -1;20886 \
    -1;30637 -1;30641 -1;35663 -1;35680 -1;35711 -1;35715 -1;35749 -1;35770 -1;35810 -1;35814 -1;3\
    5855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07426 B08640.173;18836 B08640.239;24762 B08640.190;24781 B08640.214;25315 B08640.191;19206 B08\
    640.226;26115 B08640.192;26120 B08640.215;28926 B08640.193;29665 B08640.232;29714 B08640.194;2\
    9727 B08640.216;29920 B08640.195;33090 B08640.227;33177 B08640.196;33192 B08640.217;33848 B086\
    40.197;20810 B08640.236;30490 B08640.198;30494 B08640.218;35149 B08640.199;20886 B08640.228;30\
    637 B08640.200;30641 B08640.219;35663 B08640.201;35680 B08640.233;35711 B08640.202;35715 B0864\
    0.220;35749 B08640.203;35770 B08640.229;35810 B08640.204;35814 B08640.221;35855 B08640.205"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (68506812525724035623437066355)
    1267650600228229401496703205376, degreeTerms%
    "07432 1;07437 -1;17061 -1;17520 -1;18989 -1;20369 -1;20210 -1;20662 -1;23695 -1;23920 -1;\
      24763 -2;25316 -2;26109 -2;28928 -2;29717 -2;29923 -2;33181 -2;33852 -2;30487 -1;35151 -\
      1;30634 -1;35664 -1;35712 -1;35750 -1;35811 -1;35856 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07437 B08640.173;17061 B08640.174;17520 B08640.175;18989 B08640.176;20369 B08640.177;20210 B08\
    640.178;20662 B08640.179;23695 B08640.180;23920 B08640.181;24763 B08640.182;25316 B08640.183;2\
    6109 B08640.184;28928 B08640.185;29717 B08640.186;29923 B08640.187;33181 B08640.188;33852 B086\
    40.189;24763 B08640.190;25316 B08640.191;26109 B08640.192;28928 B08640.193;29717 B08640.194;29\
    923 B08640.195;33181 B08640.196;33852 B08640.197;30487 B08640.198;35151 B08640.199;30634 B0864\
    0.200;35664 B08640.201;35712 B08640.202;35750 B08640.203;35811 B08640.204;35856 B08640.205"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-205123) 33554432, degreeTerms% "07432 1;07436 \
    -1;17075 -1;17520 -1;18995 -1;20369 -1;20227 -1;20662 -1;23715 -1;23920 -1;24789 -2;25316 -2;2\
    6118 -2;28928 -2;29738 -2;29923 -2;33205 -2;33852 -2;30493 -1;35151 -1;30640 -1;35664 -1;3572\
    1 -1;35750 -1;35820 -1;35856 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07436 B08640.173;17075 B08640.206;17520 B08640.175;18995 B08640.207;20369 B08640.177;20227 B08\
    640.208;20662 B08640.179;23715 B08640.209;23920 B08640.181;24789 B08640.210;25316 B08640.183;2\
    6118 B08640.211;28928 B08640.185;29738 B08640.212;29923 B08640.187;33205 B08640.213;33852 B086\
    40.189;24789 B08640.214;25316 B08640.191;26118 B08640.215;28928 B08640.193;29738 B08640.216;29\
    923 B08640.195;33205 B08640.217;33852 B08640.197;30493 B08640.218;35151 B08640.199;30640 B0864\
    0.219;35664 B08640.201;35721 B08640.220;35750 B08640.203;35820 B08640.221;35856 B08640.205"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08816


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1403427) 67108864, degreeTerms% "07432 1;07435 \
    -1;17669 -1;18989 -1;18995 -1;20369 -1;23615 -1;23695 -1;23715 -1;23920 -1;19201 -2;26109 -2;2\
    6118 -2;28928 -2;33094 -2;33181 -2;33205 -2;33852 -2;20884 -1;30634 -1;30640 -1;35664 -1;3576\
    2 -1;35811 -1;35820 -1;35856 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07435 B08640.173;17669 B08640.222;18989 B08640.176;18995 B08640.207;20369 B08640.177;23615 B08\
    640.223;23695 B08640.180;23715 B08640.209;23920 B08640.181;19201 B08640.224;26109 B08640.184;2\
    6118 B08640.211;28928 B08640.185;33094 B08640.225;33181 B08640.188;33205 B08640.213;33852 B086\
    40.189;19201 B08640.226;26109 B08640.192;26118 B08640.215;28928 B08640.193;33094 B08640.227;33\
    181 B08640.196;33205 B08640.217;33852 B08640.197;20884 B08640.228;30634 B08640.200;30640 B0864\
    0.219;35664 B08640.201;35762 B08640.229;35811 B08640.204;35820 B08640.221;35856 B08640.205"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (112697) 8388608, degreeTerms% "07432 1;0743\
    4 -1;20002 -1;20210 -1;20227 -1;20662 -1;23615 -1;23695 -1;23715 -1;23920 -1;29668 -2;2971\
    7 -2;29738 -2;29923 -2;33094 -2;33181 -2;33205 -2;33852 -2;35672 -1;35712 -1;35721 -1;3575\
    0 -1;35762 -1;35811 -1;35820 -1;35856 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07434 B08640.173;20002 B08640.230;20210 B08640.178;20227 B08640.208;20662 B08640.179;23615 B08\
    640.223;23695 B08640.180;23715 B08640.209;23920 B08640.181;29668 B08640.231;29717 B08640.186;2\
    9738 B08640.212;29923 B08640.187;33094 B08640.225;33181 B08640.188;33205 B08640.213;33852 B086\
    40.189;29668 B08640.232;29717 B08640.194;29738 B08640.216;29923 B08640.195;33094 B08640.227;33\
    181 B08640.196;33205 B08640.217;33852 B08640.197;35672 B08640.233;35712 B08640.202;35721 B0864\
    0.220;35750 B08640.203;35762 B08640.229;35811 B08640.204;35820 B08640.221;35856 B08640.205"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (282218079806500231617979897535170117)
    13856374333745918986868891555570122752, degreeTerms%
    "07432 1;07433 -1;18831 -1;24763 -1;24789 -1;25316 -1;19201 -1;26109 -1;26118 -1;28928 -1;\
      29668 -1;29717 -1;29738 -1;29923 -1;33094 -1;33181 -1;33205 -1;33852 -1;20808 -1;30487 -\
      1;30493 -1;35151 -1;20884 -1;30634 -1;30640 -1;35664 -1;35672 -1;35712 -1;35721 -1;3575\
      0 -1;35762 -1;35811 -1;35820 -1;35856 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07433 B08640.234;18831 B08640.235;24763 B08640.182;24789 B08640.210;25316 B08640.183;19201 B08\
    640.224;26109 B08640.184;26118 B08640.211;28928 B08640.185;29668 B08640.231;29717 B08640.186;2\
    9738 B08640.212;29923 B08640.187;33094 B08640.225;33181 B08640.188;33205 B08640.213;33852 B086\
    40.189;20808 B08640.236;30487 B08640.198;30493 B08640.218;35151 B08640.199;20884 B08640.228;30\
    634 B08640.200;30640 B08640.219;35664 B08640.201;35672 B08640.233;35712 B08640.202;35721 B0864\
    0.220;35750 B08640.203;35762 B08640.229;35811 B08640.204;35820 B08640.221;35856 B08640.205"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1366833) 67108864, degreeTerms% "07432 1;07433 -\
    1;18831 -1;24763 -1;24789 -1;25316 -1;19201 -1;26109 -1;26118 -1;28928 -1;29668 -1;29717 -1;29\
    738 -1;29923 -1;33094 -1;33181 -1;33205 -1;33852 -1;20808 -1;30487 -1;30493 -1;35151 -1;20884 \
    -1;30634 -1;30640 -1;35664 -1;35672 -1;35712 -1;35721 -1;35750 -1;35762 -1;35811 -1;35820 -1;3\
    5856 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (2310741) 67108864, degreeTerms% "01695 1;01706 -\
    1;04320 -1;04449 -1;07785 -1;08110 -1;07712 -1;08068 -1;11117 -1;11527 -1;07782 -1;08108 -1;11\
    172 -1;11579 -1;11116 -1;11526 -1;11788 -1;11883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01706 B08640.141;04320 B08640.142;04449 B08640.254;07712 B08640.144;08068 B08640.145;07782 B08\
    640.146;08108 B08640.147;11116 B08640.148;11526 B08640.149;07785 B08640.150;08110 B08640.255;1\
    1117 B08640.152;11527 B08640.153;11172 B08640.154;11579 B08640.155;11788 B08640.156;11883 B086\
    40.157"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1926433) 67108864, degreeTerms% "01695 1;01702 \
    -1;04362 -1;04449 -1;07845 -1;08110 -1;07823 -1;08068 -1;11198 -1;11527 -1;07842 -1;08108 -1;1\
    1232 -1;11579 -1;11197 -1;11526 -1;11823 -1;11883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01702 B08640.141;04362 B08640.158;04449 B08640.254;07823 B08640.159;08068 B08640.145;07842 B08\
    640.160;08108 B08640.147;11197 B08640.161;11526 B08640.149;07845 B08640.162;08110 B08640.255;1\
    1198 B08640.163;11527 B08640.153;11232 B08640.164;11579 B08640.155;11823 B08640.165;11883 B086\
    40.157"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-884275) 33554432, degreeTerms% "01695 1;01696 -\
    1;07442 -1;07785 -1;07845 -1;08110 -1;10931 -1;11117 -1;11198 -1;11527 -1;10958 -1;11172 -1;11\
    232 -1;11579 -1;11762 -1;11788 -1;11823 -1;11883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01696 B08640.141;07442 B08640.237;07785 B08640.150;07845 B08640.162;08110 B08640.255;10931 B08\
    640.168;11117 B08640.152;11198 B08640.163;11527 B08640.153;10958 B08640.172;11172 B08640.154;1\
    1232 B08640.164;11579 B08640.155;11762 B08640.169;11788 B08640.156;11823 B08640.165;11883 B086\
    40.157"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1037711) 33554432, degreeTerms% "01695 1;01699 -\
    1;07408 -1;07712 -1;07823 -1;08068 -1;10931 -1;11117 -1;11198 -1;11527 -1;10930 -1;11116 -1;11\
    197 -1;11526 -1;11762 -1;11788 -1;11823 -1;11883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01699 B08640.141;07408 B08640.166;07712 B08640.144;07823 B08640.159;08068 B08640.145;10930 B08\
    640.167;11116 B08640.148;11197 B08640.161;11526 B08640.149;10931 B08640.168;11117 B08640.152;1\
    1198 B08640.163;11527 B08640.153;11762 B08640.169;11788 B08640.156;11823 B08640.165;11883 B086\
    40.157"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2021793) 67108864, degreeTerms% "01695 1;01697 \
    -1;07439 -1;07782 -1;07842 -1;08108 -1;10958 -1;11172 -1;11232 -1;11579 -1;10930 -1;11116 -1;1\
    1197 -1;11526 -1;11762 -1;11788 -1;11823 -1;11883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01697 B08640.141;07439 B08640.171;07782 B08640.146;07842 B08640.160;08108 B08640.147;10930 B08\
    640.167;11116 B08640.148;11197 B08640.161;11526 B08640.149;10958 B08640.172;11172 B08640.154;1\
    1232 B08640.164;11579 B08640.155;11762 B08640.169;11788 B08640.156;11823 B08640.165;11883 B086\
    40.157"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1007293) 16777216, degreeTerms% "07438 1;07\
    444 -1;17062 -1;17521 -1;19008 -1;20376 -1;20218 -1;20664 -1;23704 -1;23922 -1;24765 -1;25\
    318 -1;26140 -1;28939 -1;29718 -1;29924 -1;33182 -1;33853 -1;24780 -1;25326 -1;26146 -1;28\
    946 -1;29726 -1;29931 -1;33191 -1;33861 -1;30503 -1;35152 -1;30648 -1;35665 -1;35713 -1;35\
    751 -1;35812 -1;35857 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07444 B08640.173;17062 B08640.174;17521 B08640.175;19008 B08640.176;20376 B08640.177;20218 B08\
    640.178;20664 B08640.179;23704 B08640.180;23922 B08640.181;24765 B08640.182;25318 B08640.183;2\
    6140 B08640.184;28939 B08640.185;29718 B08640.186;29924 B08640.187;33182 B08640.188;33853 B086\
    40.189;24780 B08640.190;25326 B08640.191;26146 B08640.192;28946 B08640.193;29726 B08640.194;29\
    931 B08640.195;33191 B08640.196;33861 B08640.197;30503 B08640.198;35152 B08640.199;30648 B0864\
    0.200;35665 B08640.201;35713 B08640.202;35751 B08640.203;35812 B08640.204;35857 B08640.205"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1863759) 33554432, degreeTerms% "07438 1;07\
    443 -1;17076 -1;17521 -1;19015 -1;20376 -1;20229 -1;20664 -1;23717 -1;23922 -1;24791 -1;25\
    318 -1;26155 -1;28939 -1;29739 -1;29924 -1;33206 -1;33853 -1;24795 -1;25326 -1;26160 -1;28\
    946 -1;29744 -1;29931 -1;33212 -1;33861 -1;30515 -1;35152 -1;30655 -1;35665 -1;35722 -1;35\
    751 -1;35821 -1;35857 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07443 B08640.173;17076 B08640.206;17521 B08640.175;19015 B08640.207;20376 B08640.177;20229 B08\
    640.208;20664 B08640.179;23717 B08640.209;23922 B08640.181;24791 B08640.210;25318 B08640.183;2\
    6155 B08640.211;28939 B08640.185;29739 B08640.212;29924 B08640.187;33206 B08640.213;33853 B086\
    40.189;24795 B08640.214;25326 B08640.191;26160 B08640.215;28946 B08640.193;29744 B08640.216;29\
    931 B08640.195;33212 B08640.217;33861 B08640.197;30515 B08640.218;35152 B08640.199;30655 B0864\
    0.219;35665 B08640.201;35722 B08640.220;35751 B08640.203;35821 B08640.221;35857 B08640.205"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-443225545221593910794897971582530085)
    6072066657502822484839632301002326016, degreeTerms%
    "07438 1;07442 -1;17675 -1;19008 -1;19015 -1;20376 -1;23617 -1;23704 -1;23717 -1;23922 -1;\
      19216 -1;26140 -1;26155 -1;28939 -1;33095 -1;33182 -1;33206 -1;33853 -1;19223 -1;26146 -\
      1;26160 -1;28946 -1;33103 -1;33191 -1;33212 -1;33861 -1;20889 -1;30648 -1;30655 -1;3566\
      5 -1;35771 -1;35812 -1;35821 -1;35857 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07442 B08640.173;17675 B08640.222;19008 B08640.176;19015 B08640.207;20376 B08640.177;23617 B08\
    640.223;23704 B08640.180;23717 B08640.209;23922 B08640.181;19216 B08640.224;26140 B08640.184;2\
    6155 B08640.211;28939 B08640.185;33095 B08640.225;33182 B08640.188;33206 B08640.213;33853 B086\
    40.189;19223 B08640.226;26146 B08640.192;26160 B08640.215;28946 B08640.193;33103 B08640.227;33\
    191 B08640.196;33212 B08640.217;33861 B08640.197;20889 B08640.228;30648 B08640.200;30655 B0864\
    0.219;35665 B08640.201;35771 B08640.256;35812 B08640.204;35821 B08640.221;35857 B08640.205"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-15735330323211404055494667696280049)
    4048044438335214989893088200668217344, degreeTerms%
    "07438 1;07441 -1;20004 -1;20218 -1;20229 -1;20664 -1;23617 -1;23704 -1;23717 -1;23922 -1;\
      29660 -1;29718 -1;29739 -1;29924 -1;33095 -1;33182 -1;33206 -1;33853 -1;29669 -1;29726 -\
      1;29744 -1;29931 -1;33103 -1;33191 -1;33212 -1;33861 -1;35681 -1;35713 -1;35722 -1;3575\
      1 -1;35771 -1;35812 -1;35821 -1;35857 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07441 B08640.173;20004 B08640.230;20218 B08640.178;20229 B08640.208;20664 B08640.179;23617 B08\
    640.223;23704 B08640.180;23717 B08640.209;23922 B08640.181;29660 B08640.238;29718 B08640.186;2\
    9739 B08640.212;29924 B08640.187;33095 B08640.225;33182 B08640.188;33206 B08640.213;33853 B086\
    40.189;29669 B08640.257;29726 B08640.194;29744 B08640.216;29931 B08640.195;33103 B08640.227;33\
    191 B08640.196;33212 B08640.217;33861 B08640.197;35681 B08640.258;35713 B08640.202;35722 B0864\
    0.220;35751 B08640.203;35771 B08640.256;35812 B08640.204;35821 B08640.221;35857 B08640.205"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (704679) 8388608, degreeTerms% "07438 1;0744\
    0 -1;18829 -1;24765 -1;24791 -1;25318 -1;19216 -1;26140 -1;26155 -1;28939 -1;29660 -1;2971\
    8 -1;29739 -1;29924 -1;33095 -1;33182 -1;33206 -1;33853 -1;20815 -1;30503 -1;30515 -1;3515\
    2 -1;20889 -1;30648 -1;30655 -1;35665 -1;35681 -1;35713 -1;35722 -1;35751 -1;35771 -1;3581\
    2 -1;35821 -1;35857 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07440 B08640.173;18829 B08640.259;24765 B08640.182;24791 B08640.210;25318 B08640.183;19216 B08\
    640.224;26140 B08640.184;26155 B08640.211;28939 B08640.185;29660 B08640.238;29718 B08640.186;2\
    9739 B08640.212;29924 B08640.187;33095 B08640.225;33182 B08640.188;33206 B08640.213;33853 B086\
    40.189;20815 B08640.236;30503 B08640.198;30515 B08640.218;35152 B08640.199;20889 B08640.228;30\
    648 B08640.200;30655 B08640.219;35665 B08640.201;35681 B08640.258;35713 B08640.202;35722 B0864\
    0.220;35751 B08640.203;35771 B08640.256;35812 B08640.204;35821 B08640.221;35857 B08640.205"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1183657) 67108864, degreeTerms% "07438 1;0\
    7439 -1;18840 -1;24780 -1;24795 -1;25326 -1;19223 -1;26146 -1;26160 -1;28946 -1;29669 -1;2\
    9726 -1;29744 -1;29931 -1;33103 -1;33191 -1;33212 -1;33861 -1;20815 -1;30503 -1;30515 -1;3\
    5152 -1;20889 -1;30648 -1;30655 -1;35665 -1;35681 -1;35713 -1;35722 -1;35751 -1;35771 -1;3\
    5812 -1;35821 -1;35857 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07439 B08640.173;18840 B08640.239;24780 B08640.190;24795 B08640.214;25326 B08640.191;19223 B08\
    640.226;26146 B08640.192;26160 B08640.215;28946 B08640.193;29669 B08640.257;29726 B08640.194;2\
    9744 B08640.216;29931 B08640.195;33103 B08640.227;33191 B08640.196;33212 B08640.217;33861 B086\
    40.197;20815 B08640.236;30503 B08640.198;30515 B08640.218;35152 B08640.199;20889 B08640.228;30\
    648 B08640.200;30655 B08640.219;35665 B08640.201;35681 B08640.258;35713 B08640.202;35722 B0864\
    0.220;35751 B08640.203;35771 B08640.256;35812 B08640.204;35821 B08640.221;35857 B08640.205"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01711 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (3788089) 67108864, degreeTerms% "01711 1;01722 \
    -1;04326 -1;04454 -1;07791 -1;08115 -1;07724 -2;08079 -2;11130 -2;11540 -2;11123 -1;11533 -1;1\
    1794 -1;11889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01722 B08640.141;04326 B08640.142;04454 B08640.254;07724 B08640.144;08079 B08640.145;07724 B08\
    640.146;08079 B08640.147;11123 B08640.148;11533 B08640.149;07791 B08640.150;08115 B08640.255;1\
    1130 B08640.152;11540 B08640.153;11130 B08640.154;11540 B08640.155;11794 B08640.156;11889 B086\
    40.157"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08816
end
end
end

/- ENReplay.Batches.Degree.B0138 -/
section
/- ENReplay.Batches.Degree.B0138 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08832


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01711 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-274537) 16777216, degreeTerms% "01711 1;01718 -\
    1;04368 -1;04454 -1;07851 -1;08115 -1;07829 -2;08079 -2;11211 -2;11540 -2;11204 -1;11533 -1;11\
    828 -1;11889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01718 B08832.0;04368 B08832.1;04454 B08832.2;07829 B08832.3;08079 B08832.4;07829 B08832.5;0807\
    9 B08832.6;11204 B08832.7;11533 B08832.8;07851 B08832.9;08115 B08832.10;11211 B08832.11;11540 \
    B08832.12;11211 B08832.13;11540 B08832.14;11828 B08832.15;11889 B08832.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01711 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-5027159) 67108864, degreeTerms% "01711 1;01712 \
    -1;07448 -1;07791 -1;07851 -1;08115 -1;10941 -2;11130 -2;11211 -2;11540 -2;11765 -1;11794 -1;1\
    1828 -1;11889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01712 B08832.0;07448 B08832.17;07791 B08832.18;07851 B08832.9;08115 B08832.10;10941 B08832.19;\
    11130 B08832.20;11211 B08832.11;11540 B08832.12;10941 B08832.21;11130 B08832.22;11211 B08832.1\
    3;11540 B08832.14;11765 B08832.23;11794 B08832.24;11828 B08832.15;11889 B08832.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01711 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-355935) 16777216, degreeTerms% "01711 1;01714 -\
    1;07414 -1;07724 -1;07829 -1;08079 -1;10941 -1;11130 -1;11211 -1;11540 -1;10934 -1;11123 -1;11\
    204 -1;11533 -1;11765 -1;11794 -1;11828 -1;11889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01714 B08832.25;07414 B08832.26;07724 B08832.27;07829 B08832.3;08079 B08832.4;10934 B08832.28;\
    11123 B08832.29;11204 B08832.7;11533 B08832.8;10941 B08832.19;11130 B08832.20;11211 B08832.11;\
    11540 B08832.12;11765 B08832.23;11794 B08832.24;11828 B08832.15;11889 B08832.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-355935) 16777216, degreeTerms% "01711 1;01714 -\
    1;07414 -1;07724 -1;07829 -1;08079 -1;10941 -1;11130 -1;11211 -1;11540 -1;10934 -1;11123 -1;11\
    204 -1;11533 -1;11765 -1;11794 -1;11828 -1;11889 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07445 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-133044601628909658609240113865887585)
    3464093583436479746717222888892530688, degreeTerms%
    "07445 1;07450 -1;17063 -1;17522 -1;19009 -1;20377 -1;20219 -1;20665 -1;23705 -1;23923 -1;\
      24767 -2;25320 -2;26141 -2;28940 -2;29719 -2;29925 -2;33183 -2;33854 -2;30506 -1;35153 -\
      1;30651 -1;35666 -1;35714 -1;35752 -1;35813 -1;35858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07450 B08832.30;17063 B08832.31;17522 B08832.32;19009 B08832.33;20377 B08832.34;20219 B08832.3\
    5;20665 B08832.36;23705 B08832.37;23923 B08832.38;24767 B08832.39;25320 B08832.40;26141 B08832\
    .41;28940 B08832.42;29719 B08832.43;29925 B08832.44;33183 B08832.45;33854 B08832.46;24767 B088\
    32.47;25320 B08832.48;26141 B08832.49;28940 B08832.50;29719 B08832.51;29925 B08832.52;33183 B0\
    8832.53;33854 B08832.54;30506 B08832.55;35153 B08832.56;30651 B08832.57;35666 B08832.58;35714 \
    B08832.59;35752 B08832.60;35813 B08832.61;35858 B08832.62"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07445 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-5355707) 67108864, degreeTerms% "07445 1;07449 \
    -1;17077 -1;17522 -1;19016 -1;20377 -1;20230 -1;20665 -1;23718 -1;23923 -1;24792 -2;25320 -2;2\
    6157 -2;28940 -2;29740 -2;29925 -2;33207 -2;33854 -2;30516 -1;35153 -1;30656 -1;35666 -1;3572\
    3 -1;35752 -1;35822 -1;35858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07449 B08832.30;17077 B08832.63;17522 B08832.32;19016 B08832.64;20377 B08832.34;20230 B08832.6\
    5;20665 B08832.36;23718 B08832.66;23923 B08832.38;24792 B08832.67;25320 B08832.40;26157 B08832\
    .68;28940 B08832.42;29740 B08832.69;29925 B08832.44;33207 B08832.70;33854 B08832.46;24792 B088\
    32.71;25320 B08832.48;26157 B08832.72;28940 B08832.50;29740 B08832.73;29925 B08832.52;33207 B0\
    8832.74;33854 B08832.54;30516 B08832.75;35153 B08832.56;30656 B08832.76;35666 B08832.58;35723 \
    B08832.77;35752 B08832.60;35822 B08832.78;35858 B08832.62"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07445 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1338053246417253695019673870671)
    20282409603651670423947251286016, degreeTerms%
    "07445 1;07448 -1;17676 -1;19009 -1;19016 -1;20377 -1;23618 -1;23705 -1;23718 -1;23923 -1;\
      19219 -2;26141 -2;26157 -2;28940 -2;33096 -2;33183 -2;33207 -2;33854 -2;20891 -1;30651 -\
      1;30656 -1;35666 -1;35772 -1;35813 -1;35822 -1;35858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07448 B08832.30;17676 B08832.79;19009 B08832.33;19016 B08832.64;20377 B08832.34;23618 B08832.8\
    0;23705 B08832.37;23718 B08832.66;23923 B08832.38;19219 B08832.81;26141 B08832.41;26157 B08832\
    .68;28940 B08832.42;33096 B08832.82;33183 B08832.45;33207 B08832.70;33854 B08832.46;19219 B088\
    32.83;26141 B08832.49;26157 B08832.72;28940 B08832.50;33096 B08832.84;33183 B08832.53;33207 B0\
    8832.74;33854 B08832.54;20891 B08832.85;30651 B08832.57;30656 B08832.76;35666 B08832.58;35772 \
    B08832.86;35813 B08832.61;35822 B08832.78;35858 B08832.62"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07445 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (916911465760634389509425464170474847)
    13856374333745918986868891555570122752, degreeTerms%
    "07445 1;07447 -1;20005 -1;20219 -1;20230 -1;20665 -1;23618 -1;23705 -1;23718 -1;23923 -1;\
      29662 -2;29719 -2;29740 -2;29925 -2;33096 -2;33183 -2;33207 -2;33854 -2;35682 -1;35714 -\
      1;35723 -1;35752 -1;35772 -1;35813 -1;35822 -1;35858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07447 B08832.30;20005 B08832.87;20219 B08832.35;20230 B08832.65;20665 B08832.36;23618 B08832.8\
    0;23705 B08832.37;23718 B08832.66;23923 B08832.38;29662 B08832.88;29719 B08832.43;29740 B08832\
    .69;29925 B08832.44;33096 B08832.82;33183 B08832.45;33207 B08832.70;33854 B08832.46;29662 B088\
    32.89;29719 B08832.51;29740 B08832.73;29925 B08832.52;33096 B08832.84;33183 B08832.53;33207 B0\
    8832.74;33854 B08832.54;35682 B08832.90;35714 B08832.59;35723 B08832.77;35752 B08832.60;35772 \
    B08832.86;35813 B08832.61;35822 B08832.78;35858 B08832.62"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07445 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-304531120328467769176710747543787405)
    13856374333745918986868891555570122752, degreeTerms%
    "07445 1;07446 -1;18835 -1;24767 -1;24792 -1;25320 -1;19219 -1;26141 -1;26157 -1;28940 -1;\
      29662 -1;29719 -1;29740 -1;29925 -1;33096 -1;33183 -1;33207 -1;33854 -1;20818 -1;30506 -\
      1;30516 -1;35153 -1;20891 -1;30651 -1;30656 -1;35666 -1;35682 -1;35714 -1;35723 -1;3575\
      2 -1;35772 -1;35813 -1;35822 -1;35858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07446 B08832.91;18835 B08832.92;24767 B08832.39;24792 B08832.67;25320 B08832.40;19219 B08832.8\
    1;26141 B08832.41;26157 B08832.68;28940 B08832.42;29662 B08832.88;29719 B08832.43;29740 B08832\
    .69;29925 B08832.44;33096 B08832.82;33183 B08832.45;33207 B08832.70;33854 B08832.46;20818 B088\
    32.93;30506 B08832.55;30516 B08832.75;35153 B08832.56;20891 B08832.85;30651 B08832.57;30656 B0\
    8832.76;35666 B08832.58;35682 B08832.90;35714 B08832.59;35723 B08832.77;35752 B08832.60;35772 \
    B08832.86;35813 B08832.61;35822 B08832.78;35858 B08832.62"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1474901) 67108864, degreeTerms% "07445 1;07\
    446 -1;18835 -1;24767 -1;24792 -1;25320 -1;19219 -1;26141 -1;26157 -1;28940 -1;29662 -1;29\
    719 -1;29740 -1;29925 -1;33096 -1;33183 -1;33207 -1;33854 -1;20818 -1;30506 -1;30516 -1;35\
    153 -1;20891 -1;30651 -1;30656 -1;35666 -1;35682 -1;35714 -1;35723 -1;35752 -1;35772 -1;35\
    813 -1;35822 -1;35858 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01727 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-439121) 67108864, degreeTerms% "01727 1;01734 \
    -1;04338 -1;04459 -1;07805 -1;08121 -1;07731 -1;08086 -1;11137 -1;11547 -1;07802 -1;08119 -1;1\
    1185 -1;11585 -1;11136 -1;11546 -1;11810 -1;11895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01734 B08832.94;04338 B08832.95;04459 B08832.2;07731 B08832.27;08086 B08832.4;07802 B08832.96;\
    08119 B08832.6;11136 B08832.29;11546 B08832.8;07805 B08832.18;08121 B08832.10;11137 B08832.20;\
    11547 B08832.12;11185 B08832.22;11585 B08832.14;11810 B08832.24;11895 B08832.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-439121) 67108864, degreeTerms% "01727 1;01734 \
    -1;04338 -1;04459 -1;07805 -1;08121 -1;07731 -1;08086 -1;11137 -1;11547 -1;07802 -1;08119 -1;1\
    1185 -1;11585 -1;11136 -1;11546 -1;11810 -1;11895 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01727 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-96317) 8388608, degreeTerms% "01727 1;0172\
    8 -1;07455 -1;07805 -2;08121 -1;10937 -1;11137 -2;11547 -1;10964 -1;11185 -2;11585 -1;1176\
    7 -1;11810 -2;11895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01728 B08832.0;07455 B08832.17;07805 B08832.18;07805 B08832.9;08121 B08832.10;10937 B08832.97;\
    11137 B08832.20;11137 B08832.11;11547 B08832.12;10964 B08832.21;11185 B08832.22;11185 B08832.1\
    3;11585 B08832.14;11767 B08832.98;11810 B08832.24;11810 B08832.15;11895 B08832.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01727 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (975) 1048576, degreeTerms% "01727 1;01731 -1;07\
    421 -1;07731 -2;08086 -1;10937 -1;11137 -2;11547 -1;10936 -1;11136 -2;11546 -1;11767 -1;11810 \
    -2;11895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01731 B08832.0;07421 B08832.26;07731 B08832.27;07731 B08832.3;08086 B08832.4;10936 B08832.99;1\
    1136 B08832.29;11136 B08832.7;11546 B08832.8;10937 B08832.97;11137 B08832.20;11137 B08832.11;1\
    1547 B08832.12;11767 B08832.98;11810 B08832.24;11810 B08832.15;11895 B08832.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01727 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-34271) 33554432, degreeTerms% "01727 1;01729 -\
    1;07452 -1;07802 -2;08119 -1;10964 -1;11185 -2;11585 -1;10936 -1;11136 -2;11546 -1;11767 -1;11\
    810 -2;11895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01729 B08832.0;07452 B08832.100;07802 B08832.96;07802 B08832.5;08119 B08832.6;10936 B08832.99;\
    11136 B08832.29;11136 B08832.7;11546 B08832.8;10964 B08832.21;11185 B08832.22;11185 B08832.13;\
    11585 B08832.14;11767 B08832.98;11810 B08832.24;11810 B08832.15;11895 B08832.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-12295301094589135140777488166923089)
    659827349225996142231851978836672512, degreeTerms%
    "07451 1;07456 -1;17066 -1;17523 -1;19011 -1;20378 -1;20221 -1;20666 -1;23707 -1;23924 -1;\
      24769 -1;25321 -1;26143 -1;28941 -1;29721 -1;29926 -1;33185 -1;33855 -1;24783 -1;25327 -\
      1;26150 -1;28947 -1;29729 -1;29932 -1;33194 -1;33862 -1;30505 -1;35154 -1;30650 -1;3566\
      7 -1;35716 -1;35753 -1;35815 -1;35859 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07456 B08832.101;17066 B08832.31;17523 B08832.32;19011 B08832.33;20378 B08832.34;20221 B08832.\
    35;20666 B08832.36;23707 B08832.37;23924 B08832.38;24769 B08832.39;25321 B08832.40;26143 B0883\
    2.41;28941 B08832.42;29721 B08832.43;29926 B08832.44;33185 B08832.45;33855 B08832.46;24783 B08\
    832.47;25327 B08832.48;26150 B08832.49;28947 B08832.50;29729 B08832.51;29932 B08832.52;33194 B\
    08832.53;33862 B08832.54;30505 B08832.55;35154 B08832.56;30650 B08832.57;35667 B08832.58;3571\
    6 B08832.59;35753 B08832.60;35815 B08832.61;35859 B08832.62"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08848


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-312629) 16777216, degreeTerms% "07451 1;07456 -\
    1;17066 -1;17523 -1;19011 -1;20378 -1;20221 -1;20666 -1;23707 -1;23924 -1;24769 -1;25321 -1;26\
    143 -1;28941 -1;29721 -1;29926 -1;33185 -1;33855 -1;24783 -1;25327 -1;26150 -1;28947 -1;29729 \
    -1;29932 -1;33194 -1;33862 -1;30505 -1;35154 -1;30650 -1;35667 -1;35716 -1;35753 -1;35815 -1;3\
    5859 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07456 B08832.101;17066 B08832.31;17523 B08832.32;19011 B08832.33;20378 B08832.34;20221 B08832.\
    35;20666 B08832.36;23707 B08832.37;23924 B08832.38;24769 B08832.39;25321 B08832.40;26143 B0883\
    2.41;28941 B08832.42;29721 B08832.43;29926 B08832.44;33185 B08832.45;33855 B08832.46;24783 B08\
    832.47;25327 B08832.48;26150 B08832.49;28947 B08832.50;29729 B08832.51;29932 B08832.52;33194 B\
    08832.53;33862 B08832.54;30505 B08832.55;35154 B08832.56;30650 B08832.57;35667 B08832.58;3571\
    6 B08832.59;35753 B08832.60;35815 B08832.61;35859 B08832.62"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (71649930399741623337451818187)
    20282409603651670423947251286016, degreeTerms%
    "07451 1;07455 -1;17677 -1;19011 -2;20378 -1;23619 -1;23707 -2;23924 -1;19217 -1;26143 -2;\
      28941 -1;33097 -1;33185 -2;33855 -1;19224 -1;26150 -2;28947 -1;33104 -1;33194 -2;33862 -\
      1;20890 -1;30650 -2;35667 -1;35772 -1;35815 -2;35859 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07455 B08832.30;17677 B08832.79;19011 B08832.33;19011 B08832.64;20378 B08832.34;23619 B08832.8\
    0;23707 B08832.37;23707 B08832.66;23924 B08832.38;19217 B08832.81;26143 B08832.41;26143 B08832\
    .68;28941 B08832.42;33097 B08832.82;33185 B08832.45;33185 B08832.70;33855 B08832.46;19224 B088\
    32.83;26150 B08832.49;26150 B08832.72;28947 B08832.50;33104 B08832.84;33194 B08832.53;33194 B0\
    8832.74;33862 B08832.54;20890 B08832.85;30650 B08832.57;30650 B08832.76;35667 B08832.58;35772 \
    B08832.102;35815 B08832.61;35815 B08832.78;35859 B08832.62"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-24620646641631636364329726854411401)
    659827349225996142231851978836672512, degreeTerms%
    "07451 1;07454 -1;20006 -1;20221 -2;20666 -1;23619 -1;23707 -2;23924 -1;29663 -1;29721 -2;\
      29926 -1;33097 -1;33185 -2;33855 -1;29670 -1;29729 -2;29932 -1;33104 -1;33194 -2;33862 -\
      1;35682 -1;35716 -2;35753 -1;35772 -1;35815 -2;35859 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07454 B08832.30;20006 B08832.87;20221 B08832.35;20221 B08832.65;20666 B08832.36;23619 B08832.8\
    0;23707 B08832.37;23707 B08832.66;23924 B08832.38;29663 B08832.88;29721 B08832.43;29721 B08832\
    .69;29926 B08832.44;33097 B08832.82;33185 B08832.45;33185 B08832.70;33855 B08832.46;29670 B088\
    32.89;29729 B08832.51;29729 B08832.73;29932 B08832.52;33104 B08832.84;33194 B08832.53;33194 B0\
    8832.74;33862 B08832.54;35682 B08832.103;35716 B08832.59;35716 B08832.77;35753 B08832.60;3577\
    2 B08832.102;35815 B08832.61;35815 B08832.78;35859 B08832.62"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1114513) 16777216, degreeTerms% "07451 1;07453 -\
    1;18830 -1;24769 -2;25321 -1;19217 -1;26143 -2;28941 -1;29663 -1;29721 -2;29926 -1;33097 -1;33\
    185 -2;33855 -1;20816 -1;30505 -2;35154 -1;20890 -1;30650 -2;35667 -1;35682 -1;35716 -2;35753 \
    -1;35772 -1;35815 -2;35859 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07453 B08832.30;18830 B08832.92;24769 B08832.39;24769 B08832.67;25321 B08832.40;19217 B08832.8\
    1;26143 B08832.41;26143 B08832.68;28941 B08832.42;29663 B08832.88;29721 B08832.43;29721 B08832\
    .69;29926 B08832.44;33097 B08832.82;33185 B08832.45;33185 B08832.70;33855 B08832.46;20816 B088\
    32.93;30505 B08832.55;30505 B08832.75;35154 B08832.56;20890 B08832.85;30650 B08832.57;30650 B0\
    8832.76;35667 B08832.58;35682 B08832.103;35716 B08832.59;35716 B08832.77;35753 B08832.60;3577\
    2 B08832.102;35815 B08832.61;35815 B08832.78;35859 B08832.62"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3794645) 67108864, degreeTerms% "07451 1;07452 \
    -1;18841 -1;24783 -2;25327 -1;19224 -1;26150 -2;28947 -1;29670 -1;29729 -2;29932 -1;33104 -1;3\
    3194 -2;33862 -1;20816 -1;30505 -2;35154 -1;20890 -1;30650 -2;35667 -1;35682 -1;35716 -2;3575\
    3 -1;35772 -1;35815 -2;35859 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07452 B08832.30;18841 B08832.104;24783 B08832.47;24783 B08832.71;25327 B08832.48;19224 B08832.\
    83;26150 B08832.49;26150 B08832.72;28947 B08832.50;29670 B08832.89;29729 B08832.51;29729 B0883\
    2.73;29932 B08832.52;33104 B08832.84;33194 B08832.53;33194 B08832.74;33862 B08832.54;20816 B08\
    832.93;30505 B08832.55;30505 B08832.75;35154 B08832.56;20890 B08832.85;30650 B08832.57;30650 B\
    08832.76;35667 B08832.58;35682 B08832.103;35716 B08832.59;35716 B08832.77;35753 B08832.60;3577\
    2 B08832.102;35815 B08832.61;35815 B08832.78;35859 B08832.62"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01739 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (800243) 67108864, degreeTerms% "01739 1;0174\
    6 -1;04344 -1;04463 -1;07812 -1;08125 -1;07737 -1;08095 -2;11151 -1;11558 -2;07795 -1;1117\
    8 -1;11143 -1;11552 -1;11816 -1;11900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01746 B08832.105;04344 B08832.95;04463 B08832.2;07737 B08832.27;08095 B08832.4;07795 B088\
      32.96;08095 B08832.106;11143 B08832.29;11552 B08832.8;07812 B08832.18;08125 B08832.10;11\
      151 B08832.20;11558 B08832.12;11178 B08832.22;11558 B08832.107;11816 B08832.24;11900 B08\
      832.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01739 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (800243) 67108864, degreeTerms% "01739 1;0174\
    6 -1;04344 -1;04463 -1;07812 -1;08125 -1;07795 -1;08095 -2;11178 -1;11558 -2;07737 -1;1115\
    1 -1;11143 -1;11552 -1;11816 -1;11900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01746 B08832.105;04344 B08832.95;04463 B08832.2;07737 B08832.27;08095 B08832.4;07795 B088\
      32.96;08095 B08832.106;11143 B08832.29;11552 B08832.8;07812 B08832.18;08125 B08832.10;11\
      151 B08832.20;11558 B08832.12;11178 B08832.22;11558 B08832.107;11816 B08832.24;11900 B08\
      832.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01739 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-828345) 8388608, degreeTerms% "01739 1;0174\
    0 -1;07460 -1;07812 -2;08125 -1;10951 -2;11151 -2;11178 -2;11558 -2;11770 -1;11816 -2;1190\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01740 B08832.0;07460 B08832.17;07812 B08832.18;07812 B08832.108;08125 B08832.10;10951 B08832.1\
    9;11151 B08832.20;11178 B08832.11;11558 B08832.12;10951 B08832.109;11178 B08832.22;11151 B0883\
    2.13;11558 B08832.107;11770 B08832.23;11816 B08832.24;11816 B08832.110;11900 B08832.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01739 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-841073) 33554432, degreeTerms% "01739 1;01742 -\
    1;07426 -1;07737 -1;07795 -1;08095 -1;10951 -1;11151 -1;11178 -1;11558 -1;10947 -1;11143 -2;11\
    552 -1;11770 -1;11816 -2;11900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01742 B08832.105;07426 B08832.26;07737 B08832.27;07795 B08832.3;08095 B08832.4;10947 B088\
      32.28;11143 B08832.29;11143 B08832.111;11552 B08832.8;10951 B08832.19;11151 B08832.20;11\
      178 B08832.11;11558 B08832.12;11770 B08832.23;11816 B08832.24;11816 B08832.110;11900 B08\
      832.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01739 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-841073) 33554432, degreeTerms% "01739 1;01742 -\
    1;07426 -1;07795 -1;07737 -1;08095 -1;10951 -1;11178 -1;11151 -1;11558 -1;10947 -1;11143 -2;11\
    552 -1;11770 -1;11816 -2;11900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01742 B08832.105;07426 B08832.26;07737 B08832.27;07795 B08832.3;08095 B08832.4;10947 B088\
      32.28;11143 B08832.29;11143 B08832.111;11552 B08832.8;10951 B08832.19;11151 B08832.20;11\
      178 B08832.11;11558 B08832.12;11770 B08832.23;11816 B08832.24;11816 B08832.110;11900 B08\
      832.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1762905297843525031455902187253)
    35494216806390423241907689750528, degreeTerms%
    "07457 1;07461 -1;17067 -1;17524 -1;19012 -1;20379 -1;20222 -1;20667 -1;23708 -1;23925 -1;\
      24770 -1;25323 -2;26145 -1;28942 -2;29722 -1;29927 -2;33186 -1;33856 -2;24782 -1;26148 -\
      1;29728 -1;33193 -1;30508 -1;35155 -1;30653 -1;35668 -1;35717 -1;35754 -1;35816 -1;3586\
      0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07461 B08832.112;17067 B08832.31;17524 B08832.32;19012 B08832.33;20379 B08832.34;20222 B08832.\
    35;20667 B08832.36;23708 B08832.37;23925 B08832.38;24770 B08832.39;25323 B08832.40;26145 B0883\
    2.41;28942 B08832.42;29722 B08832.43;29927 B08832.44;33186 B08832.45;33856 B08832.46;24782 B08\
    832.47;25323 B08832.113;26148 B08832.49;28942 B08832.114;29728 B08832.51;29927 B08832.115;3319\
    3 B08832.53;33856 B08832.116;30508 B08832.55;35155 B08832.56;30653 B08832.57;35668 B08832.58;3\
    5717 B08832.59;35754 B08832.60;35816 B08832.61;35860 B08832.62"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3333121) 67108864, degreeTerms% "07457 1;0\
    7461 -1;17067 -1;17524 -1;19012 -1;20379 -1;20222 -1;20667 -1;23708 -1;23925 -1;24782 -1;2\
    5323 -2;26148 -1;28942 -2;29728 -1;29927 -2;33193 -1;33856 -2;24770 -1;26145 -1;29722 -1;3\
    3186 -1;30508 -1;35155 -1;30653 -1;35668 -1;35717 -1;35754 -1;35816 -1;35860 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07461 B08832.112;17067 B08832.31;17524 B08832.32;19012 B08832.33;20379 B08832.34;20222 B08832.\
    35;20667 B08832.36;23708 B08832.37;23925 B08832.38;24770 B08832.39;25323 B08832.40;26145 B0883\
    2.41;28942 B08832.42;29722 B08832.43;29927 B08832.44;33186 B08832.45;33856 B08832.46;24782 B08\
    832.47;25323 B08832.113;26148 B08832.49;28942 B08832.114;29728 B08832.51;29927 B08832.115;3319\
    3 B08832.53;33856 B08832.116;30508 B08832.55;35155 B08832.56;30653 B08832.57;35668 B08832.58;3\
    5717 B08832.59;35754 B08832.60;35816 B08832.61;35860 B08832.62"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-120851082359262741298620752901)
    20282409603651670423947251286016, degreeTerms%
    "07457 1;07460 -1;17678 -1;19012 -2;20379 -1;23620 -1;23708 -2;23925 -1;19220 -2;26145 -2;\
      26148 -2;28942 -2;33098 -2;33186 -2;33193 -2;33856 -2;20892 -1;30653 -2;35668 -1;35773 -\
      1;35816 -2;35860 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07460 B08832.30;17678 B08832.79;19012 B08832.33;19012 B08832.117;20379 B08832.34;23620 B0\
      8832.80;23708 B08832.37;23708 B08832.118;23925 B08832.38;19220 B08832.81;26145 B08832.41\
      \x3b26148 B08832.68;28942 B08832.42;33098 B08832.82;33186 B08832.45;33193 B08832.70;3385\
      6 B08832.46;19220 B08832.119;26148 B08832.49;26145 B08832.72;28942 B08832.114;33098 B088\
      32.120;33193 B08832.53;33186 B08832.74;33856 B08832.116;20892 B08832.85;30653 B08832.57;\
      30653 B08832.121;35668 B08832.58;35773 B08832.86;35816 B08832.61;35816 B08832.122;35860 \
      B08832.62"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3321674940984489607654264615703)
    141976867225561692967630759002112, degreeTerms%
    "07457 1;07459 -1;20007 -1;20222 -2;20667 -1;23620 -1;23708 -2;23925 -1;29665 -2;29722 -2;\
      29728 -2;29927 -2;33098 -2;33186 -2;33193 -2;33856 -2;35683 -1;35717 -2;35754 -1;35773 -\
      1;35816 -2;35860 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07459 B08832.30;20007 B08832.87;20222 B08832.35;20222 B08832.123;20667 B08832.36;23620 B0\
      8832.80;23708 B08832.37;23708 B08832.118;23925 B08832.38;29665 B08832.88;29722 B08832.43\
      \x3b29728 B08832.69;29927 B08832.44;33098 B08832.82;33186 B08832.45;33193 B08832.70;3385\
      6 B08832.46;29665 B08832.124;29728 B08832.51;29722 B08832.73;29927 B08832.115;33098 B088\
      32.120;33193 B08832.53;33186 B08832.74;33856 B08832.116;35683 B08832.90;35717 B08832.59;\
      35717 B08832.125;35754 B08832.60;35773 B08832.86;35816 B08832.61;35816 B08832.122;35860 \
      B08832.62"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (44239610901864986866889061901)
    5070602400912917605986812821504, degreeTerms%
    "07457 1;07458 -1;18836 -1;24770 -1;24782 -1;25323 -1;19220 -1;26145 -1;26148 -1;28942 -1;\
      29665 -1;29722 -1;29728 -1;29927 -1;33098 -1;33186 -1;33193 -1;33856 -1;20819 -1;30508 -\
      2;35155 -1;20892 -1;30653 -2;35668 -1;35683 -1;35717 -2;35754 -1;35773 -1;35816 -2;3586\
      0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07458 B08832.112;18836 B08832.92;24770 B08832.39;24782 B08832.67;25323 B08832.40;19220 B08832.\
    81;26145 B08832.41;26148 B08832.68;28942 B08832.42;29665 B08832.88;29722 B08832.43;29728 B0883\
    2.69;29927 B08832.44;33098 B08832.82;33186 B08832.45;33193 B08832.70;33856 B08832.46;20819 B08\
    832.93;30508 B08832.55;30508 B08832.126;35155 B08832.56;20892 B08832.85;30653 B08832.57;30653 \
    B08832.121;35668 B08832.58;35683 B08832.90;35717 B08832.59;35717 B08832.125;35754 B08832.60;35\
    773 B08832.86;35816 B08832.61;35816 B08832.122;35860 B08832.62"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (146377) 16777216, degreeTerms% "07457 1;07458 -\
    1;18836 -1;24782 -1;24770 -1;25323 -1;19220 -1;26148 -1;26145 -1;28942 -1;29665 -1;29728 -1;29\
    722 -1;29927 -1;33098 -1;33193 -1;33186 -1;33856 -1;20819 -1;30508 -2;35155 -1;20892 -1;30653 \
    -2;35668 -1;35683 -1;35717 -2;35754 -1;35773 -1;35816 -2;35860 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07458 B08832.112;18836 B08832.92;24770 B08832.39;24782 B08832.67;25323 B08832.40;19220 B08832.\
    81;26145 B08832.41;26148 B08832.68;28942 B08832.42;29665 B08832.88;29722 B08832.43;29728 B0883\
    2.69;29927 B08832.44;33098 B08832.82;33186 B08832.45;33193 B08832.70;33856 B08832.46;20819 B08\
    832.93;30508 B08832.55;30508 B08832.126;35155 B08832.56;20892 B08832.85;30653 B08832.57;30653 \
    B08832.121;35668 B08832.58;35683 B08832.90;35717 B08832.59;35717 B08832.125;35754 B08832.60;35\
    773 B08832.86;35816 B08832.61;35816 B08832.122;35860 B08832.62"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08864


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1276943988625270215799404406371725)
    15333501660360662840504121972228096, degreeTerms%
    "07462 1;07468 -1;17068 -1;17525 -1;19005 -1;20381 -1;20223 -1;20668 -1;23710 -1;23927 -1;\
      24771 -1;25324 -1;26134 -1;28944 -1;29725 -1;29930 -1;33190 -1;33860 -1;24784 -1;25328 -\
      1;26135 -1;28949 -1;29732 -1;29935 -1;33198 -1;33866 -1;30499 -1;35158 -1;30645 -1;3566\
      9 -1;35718 -1;35755 -1;35817 -1;35861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07468 B08832.30;17068 B08832.31;17525 B08832.32;19005 B08832.33;20381 B08832.34;20223 B08832.3\
    5;20668 B08832.36;23710 B08832.37;23927 B08832.38;24771 B08832.39;25324 B08832.40;26134 B08832\
    .41;28944 B08832.42;29725 B08832.43;29930 B08832.44;33190 B08832.45;33860 B08832.46;24784 B088\
    32.47;25328 B08832.48;26135 B08832.49;28949 B08832.50;29732 B08832.51;29935 B08832.52;33198 B0\
    8832.53;33866 B08832.54;30499 B08832.55;35158 B08832.56;30645 B08832.57;35669 B08832.58;35718 \
    B08832.59;35755 B08832.60;35817 B08832.61;35861 B08832.62"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2035) 32768, degreeTerms% "07462 1;07467 -1;170\
    78 -1;17525 -1;19007 -1;20381 -1;20231 -1;20668 -1;23720 -1;23927 -1;24793 -1;25324 -1;26137 -\
    1;28944 -1;29743 -1;29930 -1;33211 -1;33860 -1;24796 -1;25328 -1;26139 -1;28949 -1;29747 -1;29\
    935 -1;33216 -1;33866 -1;30501 -1;35158 -1;30646 -1;35669 -1;35724 -1;35755 -1;35823 -1;35861 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07467 B08832.30;17078 B08832.63;17525 B08832.32;19007 B08832.64;20381 B08832.34;20231 B08832.6\
    5;20668 B08832.36;23720 B08832.66;23927 B08832.38;24793 B08832.67;25324 B08832.40;26137 B08832\
    .68;28944 B08832.42;29743 B08832.69;29930 B08832.44;33211 B08832.70;33860 B08832.46;24796 B088\
    32.71;25328 B08832.48;26139 B08832.72;28949 B08832.50;29747 B08832.73;29935 B08832.52;33216 B0\
    8832.74;33866 B08832.54;30501 B08832.75;35158 B08832.56;30646 B08832.76;35669 B08832.58;35724 \
    B08832.77;35755 B08832.60;35823 B08832.78;35861 B08832.62"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (663060650211167519961956844018623)
    15333501660360662840504121972228096, degreeTerms%
    "07462 1;07466 -1;17674 -1;19005 -1;19007 -1;20381 -1;23621 -1;23710 -1;23720 -1;23927 -1;\
      19213 -1;26134 -1;26137 -1;28944 -1;33102 -1;33190 -1;33211 -1;33860 -1;19215 -1;26135 -\
      1;26139 -1;28949 -1;33108 -1;33198 -1;33216 -1;33866 -1;20888 -1;30645 -1;30646 -1;3566\
      9 -1;35764 -1;35817 -1;35823 -1;35861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07466 B08832.30;17674 B08832.79;19005 B08832.33;19007 B08832.64;20381 B08832.34;23621 B08832.8\
    0;23710 B08832.37;23720 B08832.66;23927 B08832.38;19213 B08832.81;26134 B08832.41;26137 B08832\
    .68;28944 B08832.42;33102 B08832.82;33190 B08832.45;33211 B08832.70;33860 B08832.46;19215 B088\
    32.83;26135 B08832.49;26139 B08832.72;28949 B08832.50;33108 B08832.84;33198 B08832.53;33216 B0\
    8832.74;33866 B08832.54;20888 B08832.85;30645 B08832.57;30646 B08832.76;35669 B08832.58;35764 \
    B08832.102;35817 B08832.61;35823 B08832.78;35861 B08832.62"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4532281) 33554432, degreeTerms% "07462 1;07\
    465 -1;20008 -1;20223 -1;20231 -1;20668 -1;23621 -1;23710 -1;23720 -1;23927 -1;29667 -1;29\
    725 -1;29743 -1;29930 -1;33102 -1;33190 -1;33211 -1;33860 -1;29672 -1;29732 -1;29747 -1;29\
    935 -1;33108 -1;33198 -1;33216 -1;33866 -1;35674 -1;35718 -1;35724 -1;35755 -1;35764 -1;35\
    817 -1;35823 -1;35861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07465 B08832.30;20008 B08832.87;20223 B08832.35;20231 B08832.65;20668 B08832.36;23621 B08832.8\
    0;23710 B08832.37;23720 B08832.66;23927 B08832.38;29667 B08832.88;29725 B08832.43;29743 B08832\
    .69;29930 B08832.44;33102 B08832.82;33190 B08832.45;33211 B08832.70;33860 B08832.46;29672 B088\
    32.89;29732 B08832.51;29747 B08832.73;29935 B08832.52;33108 B08832.84;33198 B08832.53;33216 B0\
    8832.74;33866 B08832.54;35674 B08832.103;35718 B08832.59;35724 B08832.77;35755 B08832.60;3576\
    4 B08832.102;35817 B08832.61;35823 B08832.78;35861 B08832.62"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (904778197571770092092597243272963)
    7666750830180331420252060986114048, degreeTerms%
    "07462 1;07464 -1;18834 -1;24771 -1;24793 -1;25324 -1;19213 -1;26134 -1;26137 -1;28944 -1;\
      29667 -1;29725 -1;29743 -1;29930 -1;33102 -1;33190 -1;33211 -1;33860 -1;20813 -1;30499 -\
      1;30501 -1;35158 -1;20888 -1;30645 -1;30646 -1;35669 -1;35674 -1;35718 -1;35724 -1;3575\
      5 -1;35764 -1;35817 -1;35823 -1;35861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07464 B08832.30;18834 B08832.92;24771 B08832.39;24793 B08832.67;25324 B08832.40;19213 B08832.8\
    1;26134 B08832.41;26137 B08832.68;28944 B08832.42;29667 B08832.88;29725 B08832.43;29743 B08832\
    .69;29930 B08832.44;33102 B08832.82;33190 B08832.45;33211 B08832.70;33860 B08832.46;20813 B088\
    32.93;30499 B08832.55;30501 B08832.75;35158 B08832.56;20888 B08832.85;30645 B08832.57;30646 B0\
    8832.76;35669 B08832.58;35674 B08832.103;35718 B08832.59;35724 B08832.77;35755 B08832.60;3576\
    4 B08832.102;35817 B08832.61;35823 B08832.78;35861 B08832.62"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (14243433) 67108864, degreeTerms% "07462 1;07\
    463 -1;18839 -1;24784 -1;24796 -1;25328 -1;19215 -1;26135 -1;26139 -1;28949 -1;29672 -1;29\
    732 -1;29747 -1;29935 -1;33108 -1;33198 -1;33216 -1;33866 -1;20813 -1;30499 -1;30501 -1;35\
    158 -1;20888 -1;30645 -1;30646 -1;35669 -1;35674 -1;35718 -1;35724 -1;35755 -1;35764 -1;35\
    817 -1;35823 -1;35861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07463 B08832.30;18839 B08832.104;24784 B08832.47;24796 B08832.71;25328 B08832.48;19215 B08832.\
    83;26135 B08832.49;26139 B08832.72;28949 B08832.50;29672 B08832.89;29732 B08832.51;29747 B0883\
    2.73;29935 B08832.52;33108 B08832.84;33198 B08832.53;33216 B08832.74;33866 B08832.54;20813 B08\
    832.93;30499 B08832.55;30501 B08832.75;35158 B08832.56;20888 B08832.85;30645 B08832.57;30646 B\
    08832.76;35669 B08832.58;35674 B08832.103;35718 B08832.59;35724 B08832.77;35755 B08832.60;3576\
    4 B08832.102;35817 B08832.61;35823 B08832.78;35861 B08832.62"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07469 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-575915886206089145883194014207)
    5070602400912917605986812821504, degreeTerms%
    "07469 1;07473 -1;17079 -1;17526 -1;19004 -1;20384 -1;20233 -1;20669 -1;23725 -1;23930 -1;\
      24798 -2;25330 -2;26133 -2;28954 -2;29753 -2;29941 -2;33226 -2;33876 -2;30498 -1;35162 -\
      1;30644 -1;35670 -1;35725 -1;35756 -1;35824 -1;35862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07473 B08832.101;17079 B08832.31;17526 B08832.32;19004 B08832.33;20384 B08832.34;20233 B08832.\
    35;20669 B08832.36;23725 B08832.37;23930 B08832.38;24798 B08832.39;25330 B08832.40;26133 B0883\
    2.41;28954 B08832.42;29753 B08832.43;29941 B08832.44;33226 B08832.45;33876 B08832.46;24798 B08\
    832.47;25330 B08832.48;26133 B08832.49;28954 B08832.50;29753 B08832.51;29941 B08832.52;33226 B\
    08832.53;33876 B08832.54;30498 B08832.55;35162 B08832.56;30644 B08832.57;35670 B08832.58;3572\
    5 B08832.59;35756 B08832.60;35824 B08832.61;35862 B08832.62"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-952773) 8388608, degreeTerms% "07469 1;0747\
    3 -1;17079 -1;17526 -1;19004 -1;20384 -1;20233 -1;20669 -1;23725 -1;23930 -1;24798 -2;2533\
    0 -2;26133 -2;28954 -2;29753 -2;29941 -2;33226 -2;33876 -2;30498 -1;35162 -1;30644 -1;3567\
    0 -1;35725 -1;35756 -1;35824 -1;35862 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07469 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-367189254625491146893993738745570009)
    12144133315005644969679264602004652032, degreeTerms%
    "07469 1;07472 -1;17672 -1;19004 -2;20384 -1;23623 -1;23725 -2;23930 -1;19212 -2;26133 -4;2895\
    4 -2;33118 -2;33226 -4;33876 -2;20887 -1;30644 -2;35670 -1;35761 -1;35824 -2;35862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07472 B08832.30;17672 B08832.79;19004 B08832.33;19004 B08832.64;20384 B08832.34;23623 B08832.8\
    0;23725 B08832.37;23725 B08832.66;23930 B08832.38;19212 B08832.81;26133 B08832.41;26133 B08832\
    .68;28954 B08832.42;33118 B08832.82;33226 B08832.45;33226 B08832.70;33876 B08832.46;19212 B088\
    32.83;26133 B08832.49;26133 B08832.72;28954 B08832.50;33118 B08832.84;33226 B08832.53;33226 B0\
    8832.74;33876 B08832.54;20887 B08832.85;30644 B08832.57;30644 B08832.76;35670 B08832.58;35761 \
    B08832.102;35824 B08832.61;35824 B08832.78;35862 B08832.62"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07469 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1289957) 33554432, degreeTerms% "07469 1;07471 \
    -1;20010 -1;20233 -2;20669 -1;23623 -1;23725 -2;23930 -1;29675 -2;29753 -4;29941 -2;33118 -2;3\
    3226 -4;33876 -2;35671 -1;35725 -2;35756 -1;35761 -1;35824 -2;35862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07471 B08832.30;20010 B08832.87;20233 B08832.35;20233 B08832.65;20669 B08832.36;23623 B08832.8\
    0;23725 B08832.37;23725 B08832.66;23930 B08832.38;29675 B08832.88;29753 B08832.43;29753 B08832\
    .69;29941 B08832.44;33118 B08832.82;33226 B08832.45;33226 B08832.70;33876 B08832.46;29675 B088\
    32.89;29753 B08832.51;29753 B08832.73;29941 B08832.52;33118 B08832.84;33226 B08832.53;33226 B0\
    8832.74;33876 B08832.54;35671 B08832.103;35725 B08832.59;35725 B08832.77;35756 B08832.60;3576\
    1 B08832.102;35824 B08832.61;35824 B08832.78;35862 B08832.62"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07469 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-7121779) 67108864, degreeTerms% "07469 1;0\
    7470 -1;18837 -1;24798 -2;25330 -1;19212 -1;26133 -2;28954 -1;29675 -1;29753 -2;29941 -1;3\
    3118 -1;33226 -2;33876 -1;20812 -1;30498 -2;35162 -1;20887 -1;30644 -2;35670 -1;35671 -1;3\
    5725 -2;35756 -1;35761 -1;35824 -2;35862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07470 B08832.91;18837 B08832.127;24798 B08832.39;24798 B08832.67;25330 B08832.40;19212 B08832.\
    81;26133 B08832.41;26133 B08832.68;28954 B08832.42;29675 B08832.88;29753 B08832.43;29753 B0883\
    2.69;29941 B08832.44;33118 B08832.82;33226 B08832.45;33226 B08832.70;33876 B08832.46;20812 B08\
    832.93;30498 B08832.55;30498 B08832.75;35162 B08832.56;20887 B08832.85;30644 B08832.57;30644 B\
    08832.76;35670 B08832.58;35671 B08832.103;35725 B08832.59;35725 B08832.77;35756 B08832.60;3576\
    1 B08832.102;35824 B08832.61;35824 B08832.78;35862 B08832.62"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-7121779) 67108864, degreeTerms% "07469 1;0\
    7470 -1;18837 -1;24798 -2;25330 -1;19212 -1;26133 -2;28954 -1;29675 -1;29753 -2;29941 -1;3\
    3118 -1;33226 -2;33876 -1;20812 -1;30498 -2;35162 -1;20887 -1;30644 -2;35670 -1;35671 -1;3\
    5725 -2;35756 -1;35761 -1;35824 -2;35862 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01752 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-102133) 16777216, degreeTerms% "01752 1;01756 \
    -1;04374 -1;04467 -1;07870 -1;08139 -1;07868 -2;08138 -2;11258 -2;11608 -2;11257 -1;11607 -1;1\
    1833 -1;11905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01756 B08832.128;04374 B08832.129;04467 B08832.130;07868 B08832.131;08138 B08832.132;07868 B08\
    832.133;08138 B08832.134;11257 B08832.135;11607 B08832.136;07870 B08832.137;08139 B08832.138;1\
    1258 B08832.139;11608 B08832.140;11258 B08832.141;11608 B08832.142;11833 B08832.143;11905 B088\
    32.144"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-102133) 16777216, degreeTerms% "01752 1;01756 \
    -1;04374 -1;04467 -1;07870 -1;08139 -1;07868 -2;08138 -2;11258 -2;11608 -2;11257 -1;11607 -1;1\
    1833 -1;11905 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01752 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-208883) 8388608, degreeTerms% "01752 1;01753 -\
    1;07477 -1;07870 -2;08139 -1;10973 -2;11258 -4;11608 -2;11773 -1;11833 -2;11905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01753 B08832.145;07477 B08832.146;07870 B08832.137;07870 B08832.147;08139 B08832.138;10973 B08\
    832.148;11258 B08832.139;11258 B08832.149;11608 B08832.140;10973 B08832.150;11258 B08832.141;1\
    1258 B08832.151;11608 B08832.142;11773 B08832.152;11833 B08832.143;11833 B08832.153;11905 B088\
    32.144"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01752 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-378619) 67108864, degreeTerms% "01752 1;01754 \
    -1;07475 -1;07868 -2;08138 -1;10973 -1;11258 -2;11608 -1;10972 -1;11257 -2;11607 -1;11773 -1;1\
    1833 -2;11905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01754 B08832.154;07475 B08832.155;07868 B08832.131;07868 B08832.156;08138 B08832.132;10972 B08\
    832.157;11257 B08832.135;11257 B08832.158;11607 B08832.136;10973 B08832.148;11258 B08832.139;1\
    1258 B08832.149;11608 B08832.140;11773 B08832.152;11833 B08832.143;11833 B08832.153;11905 B088\
    32.144"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08880


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01752 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-378619) 67108864, degreeTerms% "01752 1;01754 -\
    1;07475 -1;07868 -2;08138 -1;10973 -1;11258 -2;11608 -1;10972 -1;11257 -2;11607 -1;11773 -1;11\
    833 -2;11905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01754 B08832.154;07475 B08832.155;07868 B08832.131;07868 B08832.156;08138 B08832.132;10972 B08\
    832.157;11257 B08832.135;11257 B08832.158;11607 B08832.136;10973 B08832.148;11258 B08832.139;1\
    1258 B08832.149;11608 B08832.140;11773 B08832.152;11833 B08832.143;11833 B08832.153;11905 B088\
    32.144"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07474 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-157869) 33554432, degreeTerms% "07474 1;07478 -\
    1;17080 -1;17527 -1;19492 -1;20385 -1;20236 -1;20671 -1;23728 -1;23932 -1;24801 -2;25333 -2;26\
    690 -2;28957 -2;29754 -2;29942 -2;33227 -2;33877 -2;34863 -1;35163 -1;35640 -1;35863 -1;35936 \
    -1;35983 -1;36070 -1;36125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07478 B08832.159;17080 B08832.160;17527 B08832.161;19492 B08832.162;20385 B08832.163;20236 B08\
    832.164;20671 B08832.165;23728 B08832.166;23932 B08832.167;24801 B08832.168;25333 B08832.169;2\
    6690 B08832.170;28957 B08832.171;29754 B08832.172;29942 B08832.173;33227 B08832.174;33877 B088\
    32.175;24801 B08832.176;25333 B08832.177;26690 B08832.178;28957 B08832.179;29754 B08832.180;29\
    942 B08832.181;33227 B08832.182;33877 B08832.183;34863 B08832.184;35163 B08832.185;35640 B0883\
    2.186;35863 B08832.187;35936 B08832.188;35983 B08832.189;36070 B08832.190;36125 B08832.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-157869) 33554432, degreeTerms% "07474 1;07478 -\
    1;17080 -1;17527 -1;19492 -1;20385 -1;20236 -1;20671 -1;23728 -1;23932 -1;24801 -2;25333 -2;26\
    690 -2;28957 -2;29754 -2;29942 -2;33227 -2;33877 -2;34863 -1;35163 -1;35640 -1;35863 -1;35936 \
    -1;35983 -1;36070 -1;36125 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07474 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-191873) 16777216, degreeTerms% "07474 1;07477 -\
    1;17761 -1;19492 -2;20385 -1;23627 -1;23728 -2;23932 -1;22839 -2;26690 -4;28957 -2;33119 -2;33\
    227 -4;33877 -2;30658 -1;35640 -2;35863 -1;36018 -1;36070 -2;36125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07477 B08832.192;17761 B08832.193;19492 B08832.162;19492 B08832.194;20385 B08832.163;23627 B08\
    832.195;23728 B08832.166;23728 B08832.196;23932 B08832.167;22839 B08832.197;26690 B08832.170;2\
    6690 B08832.198;28957 B08832.171;33119 B08832.199;33227 B08832.174;33227 B08832.200;33877 B088\
    32.175;22839 B08832.201;26690 B08832.178;26690 B08832.202;28957 B08832.179;33119 B08832.203;33\
    227 B08832.182;33227 B08832.204;33877 B08832.183;30658 B08832.205;35640 B08832.186;35640 B0883\
    2.206;35863 B08832.187;36018 B08832.207;36070 B08832.190;36070 B08832.208;36125 B08832.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07474 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (88489) 67108864, degreeTerms% "07474 1;07476 -1;\
    20013 -1;20236 -2;20671 -1;23627 -1;23728 -2;23932 -1;29677 -2;29754 -4;29942 -2;33119 -2;3322\
    7 -4;33877 -2;35894 -1;35936 -2;35983 -1;36018 -1;36070 -2;36125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07476 B08832.192;20013 B08832.209;20236 B08832.164;20236 B08832.210;20671 B08832.165;23627 B08\
    832.195;23728 B08832.166;23728 B08832.196;23932 B08832.167;29677 B08832.211;29754 B08832.172;2\
    9754 B08832.212;29942 B08832.173;33119 B08832.199;33227 B08832.174;33227 B08832.200;33877 B088\
    32.175;29677 B08832.213;29754 B08832.180;29754 B08832.214;29942 B08832.181;33119 B08832.203;33\
    227 B08832.182;33227 B08832.204;33877 B08832.183;35894 B08832.215;35936 B08832.188;35936 B0883\
    2.216;35983 B08832.189;36018 B08832.207;36070 B08832.190;36070 B08832.208;36125 B08832.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07474 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (316915) 67108864, degreeTerms% "07474 1;0747\
    5 -1;22496 -1;24801 -2;25333 -1;22839 -1;26690 -2;28957 -1;29677 -1;29754 -2;29942 -1;3311\
    9 -1;33227 -2;33877 -1;30323 -1;34863 -2;35163 -1;30658 -1;35640 -2;35863 -1;35894 -1;3593\
    6 -2;35983 -1;36018 -1;36070 -2;36125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07475 B08832.217;22496 B08832.218;24801 B08832.168;24801 B08832.219;25333 B08832.169;22839 B08\
    832.197;26690 B08832.170;26690 B08832.198;28957 B08832.171;29677 B08832.211;29754 B08832.172;2\
    9754 B08832.212;29942 B08832.173;33119 B08832.199;33227 B08832.174;33227 B08832.200;33877 B088\
    32.175;30323 B08832.220;34863 B08832.184;34863 B08832.221;35163 B08832.185;30658 B08832.205;35\
    640 B08832.186;35640 B08832.206;35863 B08832.187;35894 B08832.215;35936 B08832.188;35936 B0883\
    2.216;35983 B08832.189;36018 B08832.207;36070 B08832.190;36070 B08832.208;36125 B08832.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (316915) 67108864, degreeTerms% "07474 1;0747\
    5 -1;22496 -1;24801 -2;25333 -1;22839 -1;26690 -2;28957 -1;29677 -1;29754 -2;29942 -1;3311\
    9 -1;33227 -2;33877 -1;30323 -1;34863 -2;35163 -1;30658 -1;35640 -2;35863 -1;35894 -1;3593\
    6 -2;35983 -1;36018 -1;36070 -2;36125 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01763 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-97041) 8388608, degreeTerms% "01763 1;01772 -1;\
    04380 -1;04471 -1;07876 -1;08144 -1;07887 -2;08149 -2;11271 -2;11620 -2;11276 -1;11625 -1;1184\
    3 -1;11914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01772 B08832.145;04380 B08832.129;04471 B08832.222;07876 B08832.131;08144 B08832.132;07887 B08\
    832.133;08149 B08832.134;11271 B08832.135;11620 B08832.136;07887 B08832.137;08149 B08832.223;1\
    1271 B08832.139;11620 B08832.140;11276 B08832.141;11625 B08832.142;11843 B08832.143;11914 B088\
    32.144"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01763 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-91439) 8388608, degreeTerms% "01763 1;01768 -1;\
    04391 -1;04471 -1;07895 -1;08144 -1;07900 -2;08149 -2;11284 -2;11620 -2;11289 -1;11625 -1;1184\
    9 -1;11914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01768 B08832.145;04391 B08832.224;04471 B08832.222;07895 B08832.156;08144 B08832.132;07900 B08\
    832.225;08149 B08832.134;11284 B08832.158;11620 B08832.136;07900 B08832.147;08149 B08832.223;1\
    1284 B08832.149;11620 B08832.140;11289 B08832.151;11625 B08832.142;11849 B08832.153;11914 B088\
    32.144"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01763 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-100537) 67108864, degreeTerms% "01763 1;01765 -\
    1;07482 -1;07876 -1;07895 -1;08144 -1;10979 -2;11271 -2;11284 -2;11620 -2;11778 -1;11843 -1;11\
    849 -1;11914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01765 B08832.145;07482 B08832.155;07876 B08832.131;07895 B08832.156;08144 B08832.132;10979 B08\
    832.157;11271 B08832.135;11284 B08832.158;11620 B08832.136;10979 B08832.148;11271 B08832.139;1\
    1284 B08832.149;11620 B08832.140;11778 B08832.152;11843 B08832.143;11849 B08832.153;11914 B088\
    32.144"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01763 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (8853) 1048576, degreeTerms% "01763 1;01764 -1;0\
    7487 -1;07887 -1;07900 -1;08149 -1;10979 -1;11271 -1;11284 -1;11620 -1;10984 -1;11276 -1;1128\
    9 -1;11625 -1;11778 -1;11843 -1;11849 -1;11914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01764 B08832.226;07487 B08832.227;07887 B08832.133;07900 B08832.225;08149 B08832.134;10979 B08\
    832.157;11271 B08832.135;11284 B08832.158;11620 B08832.136;10984 B08832.150;11276 B08832.141;1\
    1289 B08832.151;11625 B08832.142;11778 B08832.152;11843 B08832.143;11849 B08832.153;11914 B088\
    32.144"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (8853) 1048576, degreeTerms% "01763 1;01764 -1;0\
    7487 -1;07887 -1;07900 -1;08149 -1;10979 -1;11271 -1;11284 -1;11620 -1;10984 -1;11276 -1;1128\
    9 -1;11625 -1;11778 -1;11843 -1;11849 -1;11914 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07479 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (82221) 16777216, degreeTerms% "07479 1;0748\
    4 -1;17081 -1;17528 -1;19470 -1;20386 -1;20237 -1;20672 -1;23729 -1;23933 -1;24802 -2;2533\
    4 -2;26656 -2;28958 -2;29756 -2;29944 -2;33229 -2;33879 -2;34865 -1;35165 -1;35642 -1;3586\
    5 -1;35937 -1;35984 -1;36071 -1;36126 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07484 B08832.192;17081 B08832.160;17528 B08832.161;19470 B08832.162;20386 B08832.163;20237 B08\
    832.164;20672 B08832.165;23729 B08832.166;23933 B08832.167;24802 B08832.168;25334 B08832.169;2\
    6656 B08832.170;28958 B08832.171;29756 B08832.172;29944 B08832.173;33229 B08832.174;33879 B088\
    32.175;24802 B08832.176;25334 B08832.177;26656 B08832.178;28958 B08832.179;29756 B08832.180;29\
    944 B08832.181;33229 B08832.182;33879 B08832.183;34865 B08832.184;35165 B08832.185;35642 B0883\
    2.186;35865 B08832.187;35937 B08832.188;35984 B08832.189;36071 B08832.190;36126 B08832.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07479 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-532827) 33554432, degreeTerms% "07479 1;07483 \
    -1;17084 -1;17528 -1;19477 -1;20386 -1;20240 -1;20672 -1;23732 -1;23933 -1;24806 -2;25334 -2;2\
    6666 -2;28958 -2;29759 -2;29944 -2;33232 -2;33879 -2;34867 -1;35165 -1;35644 -1;35865 -1;3593\
    9 -1;35984 -1;36073 -1;36126 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07483 B08832.192;17084 B08832.228;17528 B08832.161;19477 B08832.194;20386 B08832.163;20240 B08\
    832.210;20672 B08832.165;23732 B08832.196;23933 B08832.167;24806 B08832.219;25334 B08832.169;2\
    6666 B08832.198;28958 B08832.171;29759 B08832.212;29944 B08832.173;33232 B08832.200;33879 B088\
    32.175;24806 B08832.229;25334 B08832.177;26666 B08832.202;28958 B08832.179;29759 B08832.214;29\
    944 B08832.181;33232 B08832.204;33879 B08832.183;34867 B08832.221;35165 B08832.185;35644 B0883\
    2.206;35865 B08832.187;35939 B08832.216;35984 B08832.189;36073 B08832.208;36126 B08832.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07479 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-56427) 8388608, degreeTerms% "07479 1;0748\
    2 -1;17754 -1;19470 -1;19477 -1;20386 -1;23628 -1;23729 -1;23732 -1;23933 -1;22816 -2;2665\
    6 -2;26666 -2;28958 -2;33120 -2;33229 -2;33232 -2;33879 -2;30638 -1;35642 -1;35644 -1;3586\
    5 -1;36019 -1;36071 -1;36073 -1;36126 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07482 B08832.192;17754 B08832.193;19470 B08832.162;19477 B08832.194;20386 B08832.163;23628 B08\
    832.195;23729 B08832.166;23732 B08832.196;23933 B08832.167;22816 B08832.197;26656 B08832.170;2\
    6666 B08832.198;28958 B08832.171;33120 B08832.199;33229 B08832.174;33232 B08832.200;33879 B088\
    32.175;22816 B08832.201;26656 B08832.178;26666 B08832.202;28958 B08832.179;33120 B08832.203;33\
    229 B08832.182;33232 B08832.204;33879 B08832.183;30638 B08832.205;35642 B08832.186;35644 B0883\
    2.206;35865 B08832.187;36019 B08832.207;36071 B08832.190;36073 B08832.208;36126 B08832.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07479 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (125247) 67108864, degreeTerms% "07479 1;07481 -\
    1;20014 -1;20237 -1;20240 -1;20672 -1;23628 -1;23729 -1;23732 -1;23933 -1;29678 -2;29756 -2;29\
    759 -2;29944 -2;33120 -2;33229 -2;33232 -2;33879 -2;35895 -1;35937 -1;35939 -1;35984 -1;36019 \
    -1;36071 -1;36073 -1;36126 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07481 B08832.192;20014 B08832.209;20237 B08832.164;20240 B08832.210;20672 B08832.165;23628 B08\
    832.195;23729 B08832.166;23732 B08832.196;23933 B08832.167;29678 B08832.230;29756 B08832.172;2\
    9759 B08832.212;29944 B08832.173;33120 B08832.199;33229 B08832.174;33232 B08832.200;33879 B088\
    32.175;29678 B08832.231;29756 B08832.180;29759 B08832.214;29944 B08832.181;33120 B08832.203;33\
    229 B08832.182;33232 B08832.204;33879 B08832.183;35895 B08832.215;35937 B08832.188;35939 B0883\
    2.216;35984 B08832.189;36019 B08832.207;36071 B08832.190;36073 B08832.208;36126 B08832.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08880
end
end

/- ENReplay.Batches.Degree.B0139 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08896


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07479 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (53601) 67108864, degreeTerms% "07479 1;0748\
    0 -1;22489 -1;24802 -1;24806 -1;25334 -1;22816 -1;26656 -1;26666 -1;28958 -1;29678 -1;2975\
    6 -1;29759 -1;29944 -1;33120 -1;33229 -1;33232 -1;33879 -1;30308 -1;34865 -1;34867 -1;3516\
    5 -1;30638 -1;35642 -1;35644 -1;35865 -1;35895 -1;35937 -1;35939 -1;35984 -1;36019 -1;3607\
    1 -1;36073 -1;36126 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07480 B08832.217;22489 B08832.218;24802 B08832.168;24806 B08832.219;25334 B08832.169;22816 B08\
    832.197;26656 B08832.170;26666 B08832.198;28958 B08832.171;29678 B08832.230;29756 B08832.172;2\
    9759 B08832.212;29944 B08832.173;33120 B08832.199;33229 B08832.174;33232 B08832.200;33879 B088\
    32.175;30308 B08832.220;34865 B08832.184;34867 B08832.221;35165 B08832.185;30638 B08832.205;35\
    642 B08832.186;35644 B08832.206;35865 B08832.187;35895 B08832.215;35937 B08832.188;35939 B0883\
    2.216;35984 B08832.189;36019 B08832.207;36071 B08832.190;36073 B08832.208;36126 B08832.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (53601) 67108864, degreeTerms% "07479 1;0748\
    0 -1;22489 -1;24802 -1;24806 -1;25334 -1;22816 -1;26656 -1;26666 -1;28958 -1;29678 -1;2975\
    6 -1;29759 -1;29944 -1;33120 -1;33229 -1;33232 -1;33879 -1;30308 -1;34865 -1;34867 -1;3516\
    5 -1;30638 -1;35642 -1;35644 -1;35865 -1;35895 -1;35937 -1;35939 -1;35984 -1;36019 -1;3607\
    1 -1;36073 -1;36126 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01760 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-373499) 33554432, degreeTerms% "01760 1;01771 -\
    1;04379 -1;04470 -1;07889 -1;08150 -1;07874 -1;08142 -1;11270 -1;11619 -1;07886 -1;08148 -1;11\
    277 -1;11626 -1;11269 -1;11618 -1;11842 -1;11913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01771 B08832.145;04379 B08832.129;04470 B08832.130;07874 B08832.131;08142 B08832.132;07886 B08\
    832.133;08148 B08832.134;11269 B08832.135;11618 B08832.136;07889 B08832.137;08150 B08832.138;1\
    1270 B08832.139;11619 B08832.140;11277 B08832.141;11626 B08832.142;11842 B08832.143;11913 B088\
    32.144"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01760 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-12163) 1048576, degreeTerms% "01760 1;01767 -1;\
    04390 -1;04470 -1;07902 -1;08150 -1;07893 -1;08142 -1;11283 -1;11619 -1;07899 -1;08148 -1;1129\
    0 -1;11626 -1;11282 -1;11618 -1;11848 -1;11913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01767 B08832.145;04390 B08832.224;04470 B08832.130;07893 B08832.156;08142 B08832.132;07899 B08\
    832.225;08148 B08832.134;11282 B08832.158;11618 B08832.136;07902 B08832.147;08150 B08832.138;1\
    1283 B08832.149;11619 B08832.140;11290 B08832.151;11626 B08832.142;11848 B08832.153;11913 B088\
    32.144"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01760 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-738759) 67108864, degreeTerms% "01760 1;01761 -\
    1;07489 -1;07889 -1;07902 -1;08150 -1;10978 -1;11270 -1;11283 -1;11619 -1;10985 -1;11277 -1;11\
    290 -1;11626 -1;11777 -1;11842 -1;11848 -1;11913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01761 B08832.145;07489 B08832.146;07889 B08832.137;07902 B08832.147;08150 B08832.138;10978 B08\
    832.148;11270 B08832.139;11283 B08832.149;11619 B08832.140;10985 B08832.150;11277 B08832.141;1\
    1290 B08832.151;11626 B08832.142;11777 B08832.152;11842 B08832.143;11848 B08832.153;11913 B088\
    32.144"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01760 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-447277) 67108864, degreeTerms% "01760 1;01764 -\
    1;07480 -1;07874 -1;07893 -1;08142 -1;10978 -1;11270 -1;11283 -1;11619 -1;10977 -1;11269 -1;11\
    282 -1;11618 -1;11777 -1;11842 -1;11848 -1;11913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01764 B08832.145;07480 B08832.155;07874 B08832.131;07893 B08832.156;08142 B08832.132;10977 B08\
    832.157;11269 B08832.135;11282 B08832.158;11618 B08832.136;10978 B08832.148;11270 B08832.139;1\
    1283 B08832.149;11619 B08832.140;11777 B08832.152;11842 B08832.143;11848 B08832.153;11913 B088\
    32.144"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01760 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-706937) 67108864, degreeTerms% "01760 1;01762 -\
    1;07486 -1;07886 -1;07899 -1;08148 -1;10985 -1;11277 -1;11290 -1;11626 -1;10977 -1;11269 -1;11\
    282 -1;11618 -1;11777 -1;11842 -1;11848 -1;11913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01762 B08832.145;07486 B08832.227;07886 B08832.133;07899 B08832.225;08148 B08832.134;10977 B08\
    832.157;11269 B08832.135;11282 B08832.158;11618 B08832.136;10985 B08832.150;11277 B08832.141;1\
    1290 B08832.151;11626 B08832.142;11777 B08832.152;11842 B08832.143;11848 B08832.153;11913 B088\
    32.144"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-400751) 67108864, degreeTerms% "07485 1;07491 -\
    1;17082 -1;17529 -1;19493 -1;20388 -1;20239 -1;20673 -1;23731 -1;23934 -1;24803 -1;25335 -1;26\
    691 -1;28960 -1;29757 -1;29945 -1;33230 -1;33880 -1;24805 -1;25336 -1;26693 -1;28961 -1;29758 \
    -1;29946 -1;33231 -1;33881 -1;34866 -1;35166 -1;35643 -1;35866 -1;35938 -1;35985 -1;36072 -1;3\
    6127 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07491 B08832.192;17082 B08832.160;17529 B08832.161;19493 B08832.162;20388 B08832.163;20239 B08\
    832.164;20673 B08832.165;23731 B08832.166;23934 B08832.167;24803 B08832.168;25335 B08832.169;2\
    6691 B08832.170;28960 B08832.171;29757 B08832.172;29945 B08832.173;33230 B08832.174;33880 B088\
    32.175;24805 B08832.176;25336 B08832.177;26693 B08832.178;28961 B08832.179;29758 B08832.180;29\
    946 B08832.181;33231 B08832.182;33881 B08832.183;34866 B08832.184;35166 B08832.185;35643 B0883\
    2.186;35866 B08832.187;35938 B08832.188;35985 B08832.189;36072 B08832.190;36127 B08832.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-910165) 67108864, degreeTerms% "07485 1;07490 -\
    1;17085 -1;17529 -1;19495 -1;20388 -1;20241 -1;20673 -1;23733 -1;23934 -1;24807 -1;25335 -1;26\
    694 -1;28960 -1;29760 -1;29945 -1;33233 -1;33880 -1;24808 -1;25336 -1;26695 -1;28961 -1;29761 \
    -1;29946 -1;33234 -1;33881 -1;34868 -1;35166 -1;35645 -1;35866 -1;35940 -1;35985 -1;36074 -1;3\
    6127 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07490 B08832.192;17085 B08832.228;17529 B08832.161;19495 B08832.194;20388 B08832.163;20241 B08\
    832.210;20673 B08832.165;23733 B08832.196;23934 B08832.167;24807 B08832.219;25335 B08832.169;2\
    6694 B08832.198;28960 B08832.171;29760 B08832.212;29945 B08832.173;33233 B08832.200;33880 B088\
    32.175;24808 B08832.229;25336 B08832.177;26695 B08832.202;28961 B08832.179;29761 B08832.214;29\
    946 B08832.181;33234 B08832.204;33881 B08832.183;34868 B08832.221;35166 B08832.185;35645 B0883\
    2.206;35866 B08832.187;35940 B08832.216;35985 B08832.189;36074 B08832.208;36127 B08832.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (485799) 67108864, degreeTerms% "07485 1;0748\
    9 -1;17762 -1;19493 -1;19495 -1;20388 -1;23629 -1;23731 -1;23733 -1;23934 -1;22833 -1;2669\
    1 -1;26694 -1;28960 -1;33121 -1;33230 -1;33233 -1;33880 -1;22840 -1;26693 -1;26695 -1;2896\
    1 -1;33122 -1;33231 -1;33234 -1;33881 -1;30654 -1;35643 -1;35645 -1;35866 -1;36020 -1;3607\
    2 -1;36074 -1;36127 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07489 B08832.192;17762 B08832.193;19493 B08832.162;19495 B08832.194;20388 B08832.163;23629 B08\
    832.195;23731 B08832.166;23733 B08832.196;23934 B08832.167;22833 B08832.197;26691 B08832.170;2\
    6694 B08832.198;28960 B08832.171;33121 B08832.199;33230 B08832.174;33233 B08832.200;33880 B088\
    32.175;22840 B08832.201;26693 B08832.178;26695 B08832.202;28961 B08832.179;33122 B08832.203;33\
    231 B08832.182;33234 B08832.204;33881 B08832.183;30654 B08832.205;35643 B08832.186;35645 B0883\
    2.206;35866 B08832.187;36020 B08832.207;36072 B08832.190;36074 B08832.208;36127 B08832.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (179675) 67108864, degreeTerms% "07485 1;07488 -\
    1;20015 -1;20239 -1;20241 -1;20673 -1;23629 -1;23731 -1;23733 -1;23934 -1;29678 -1;29757 -1;29\
    760 -1;29945 -1;33121 -1;33230 -1;33233 -1;33880 -1;29679 -1;29758 -1;29761 -1;29946 -1;33122 \
    -1;33231 -1;33234 -1;33881 -1;35896 -1;35938 -1;35940 -1;35985 -1;36020 -1;36072 -1;36074 -1;3\
    6127 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07488 B08832.192;20015 B08832.209;20239 B08832.164;20241 B08832.210;20673 B08832.165;23629 B08\
    832.195;23731 B08832.166;23733 B08832.196;23934 B08832.167;29678 B08832.211;29757 B08832.172;2\
    9760 B08832.212;29945 B08832.173;33121 B08832.199;33230 B08832.174;33233 B08832.200;33880 B088\
    32.175;29679 B08832.213;29758 B08832.180;29761 B08832.214;29946 B08832.181;33122 B08832.203;33\
    231 B08832.182;33234 B08832.204;33881 B08832.183;35896 B08832.215;35938 B08832.188;35940 B0883\
    2.216;35985 B08832.189;36020 B08832.207;36072 B08832.190;36074 B08832.208;36127 B08832.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (160143) 33554432, degreeTerms% "07485 1;07487 -\
    1;22489 -1;24803 -1;24807 -1;25335 -1;22833 -1;26691 -1;26694 -1;28960 -1;29678 -1;29757 -1;29\
    760 -1;29945 -1;33121 -1;33230 -1;33233 -1;33880 -1;30319 -1;34866 -1;34868 -1;35166 -1;30654 \
    -1;35643 -1;35645 -1;35866 -1;35896 -1;35938 -1;35940 -1;35985 -1;36020 -1;36072 -1;36074 -1;3\
    6127 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07487 B08832.192;22489 B08832.232;24803 B08832.168;24807 B08832.219;25335 B08832.169;22833 B08\
    832.197;26691 B08832.170;26694 B08832.198;28960 B08832.171;29678 B08832.211;29757 B08832.172;2\
    9760 B08832.212;29945 B08832.173;33121 B08832.199;33230 B08832.174;33233 B08832.200;33880 B088\
    32.175;30319 B08832.220;34866 B08832.184;34868 B08832.221;35166 B08832.185;30654 B08832.205;35\
    643 B08832.186;35645 B08832.206;35866 B08832.187;35896 B08832.215;35938 B08832.188;35940 B0883\
    2.216;35985 B08832.189;36020 B08832.207;36072 B08832.190;36074 B08832.208;36127 B08832.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (14613) 8388608, degreeTerms% "07485 1;0748\
    6 -1;22497 -1;24805 -1;24808 -1;25336 -1;22840 -1;26693 -1;26695 -1;28961 -1;29679 -1;2975\
    8 -1;29761 -1;29946 -1;33122 -1;33231 -1;33234 -1;33881 -1;30319 -1;34866 -1;34868 -1;3516\
    6 -1;30654 -1;35643 -1;35645 -1;35866 -1;35896 -1;35938 -1;35940 -1;35985 -1;36020 -1;3607\
    2 -1;36074 -1;36127 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07486 B08832.192;22497 B08832.233;24805 B08832.176;24808 B08832.229;25336 B08832.177;22840 B08\
    832.201;26693 B08832.178;26695 B08832.202;28961 B08832.179;29679 B08832.213;29758 B08832.180;2\
    9761 B08832.214;29946 B08832.181;33122 B08832.203;33231 B08832.182;33234 B08832.204;33881 B088\
    32.183;30319 B08832.220;34866 B08832.184;34868 B08832.221;35166 B08832.185;30654 B08832.205;35\
    643 B08832.186;35645 B08832.206;35866 B08832.187;35896 B08832.215;35938 B08832.188;35940 B0883\
    2.216;35985 B08832.189;36020 B08832.207;36072 B08832.190;36074 B08832.208;36127 B08832.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07492 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-862983) 67108864, degreeTerms% "07492 1;07496 \
    -1;17086 -1;17530 -1;19488 -1;20390 -1;20242 -1;20674 -1;23735 -1;23936 -1;24809 -2;25337 -2;2\
    6683 -2;28963 -2;29764 -2;29949 -2;33238 -2;33885 -2;34870 -1;35168 -1;35648 -1;35869 -1;3594\
    1 -1;35986 -1;36075 -1;36128 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07496 B08832.159;17086 B08832.160;17530 B08832.161;19488 B08832.162;20390 B08832.163;20242 B08\
    832.164;20674 B08832.165;23735 B08832.166;23936 B08832.167;24809 B08832.168;25337 B08832.169;2\
    6683 B08832.170;28963 B08832.171;29764 B08832.172;29949 B08832.173;33238 B08832.174;33885 B088\
    32.175;24809 B08832.176;25337 B08832.177;26683 B08832.178;28963 B08832.179;29764 B08832.180;29\
    949 B08832.181;33238 B08832.182;33885 B08832.183;34870 B08832.184;35168 B08832.185;35648 B0883\
    2.186;35869 B08832.187;35941 B08832.188;35986 B08832.189;36075 B08832.190;36128 B08832.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-862983) 67108864, degreeTerms% "07492 1;07496 \
    -1;17086 -1;17530 -1;19488 -1;20390 -1;20242 -1;20674 -1;23735 -1;23936 -1;24809 -2;25337 -2;2\
    6683 -2;28963 -2;29764 -2;29949 -2;33238 -2;33885 -2;34870 -1;35168 -1;35648 -1;35869 -1;3594\
    1 -1;35986 -1;36075 -1;36128 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07492 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (108081) 33554432, degreeTerms% "07492 1;07495 -\
    1;17759 -1;19488 -2;20390 -1;23630 -1;23735 -2;23936 -1;22828 -2;26683 -4;28963 -2;33126 -2;33\
    238 -4;33885 -2;30647 -1;35648 -2;35869 -1;36021 -1;36075 -2;36128 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07495 B08832.192;17759 B08832.193;19488 B08832.162;19488 B08832.194;20390 B08832.163;23630 B08\
    832.195;23735 B08832.166;23735 B08832.196;23936 B08832.167;22828 B08832.197;26683 B08832.170;2\
    6683 B08832.198;28963 B08832.171;33126 B08832.199;33238 B08832.174;33238 B08832.200;33885 B088\
    32.175;22828 B08832.201;26683 B08832.178;26683 B08832.202;28963 B08832.179;33126 B08832.203;33\
    238 B08832.182;33238 B08832.204;33885 B08832.183;30647 B08832.205;35648 B08832.186;35648 B0883\
    2.206;35869 B08832.187;36021 B08832.207;36075 B08832.190;36075 B08832.208;36128 B08832.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08912


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07492 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (161413) 16777216, degreeTerms% "07492 1;0749\
    4 -1;20016 -1;20242 -2;20674 -1;23630 -1;23735 -2;23936 -1;29681 -2;29764 -4;29949 -2;3312\
    6 -2;33238 -4;33885 -2;35897 -1;35941 -2;35986 -1;36021 -1;36075 -2;36128 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07494 B08832.192;20016 B08832.209;20242 B08832.164;20242 B08832.210;20674 B08832.165;23630 B08\
    832.195;23735 B08832.166;23735 B08832.196;23936 B08832.167;29681 B08832.211;29764 B08832.172;2\
    9764 B08832.212;29949 B08832.173;33126 B08832.199;33238 B08832.174;33238 B08832.200;33885 B088\
    32.175;29681 B08832.213;29764 B08832.180;29764 B08832.214;29949 B08832.181;33126 B08832.203;33\
    238 B08832.182;33238 B08832.204;33885 B08832.183;35897 B08832.215;35941 B08832.188;35941 B0883\
    2.216;35986 B08832.189;36021 B08832.207;36075 B08832.190;36075 B08832.208;36128 B08832.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07492 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-216081) 67108864, degreeTerms% "07492 1;07493 -\
    1;22494 -1;24809 -2;25337 -1;22828 -1;26683 -2;28963 -1;29681 -1;29764 -2;29949 -1;33126 -1;33\
    238 -2;33885 -1;30312 -1;34870 -2;35168 -1;30647 -1;35648 -2;35869 -1;35897 -1;35941 -2;35986 \
    -1;36021 -1;36075 -2;36128 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07493 B08832.217;22494 B08832.218;24809 B08832.168;24809 B08832.219;25337 B08832.169;22828 B08\
    832.197;26683 B08832.170;26683 B08832.198;28963 B08832.171;29681 B08832.211;29764 B08832.172;2\
    9764 B08832.212;29949 B08832.173;33126 B08832.199;33238 B08832.174;33238 B08832.200;33885 B088\
    32.175;30312 B08832.220;34870 B08832.184;34870 B08832.221;35168 B08832.185;30647 B08832.205;35\
    648 B08832.186;35648 B08832.206;35869 B08832.187;35897 B08832.215;35941 B08832.188;35941 B0883\
    2.216;35986 B08832.189;36021 B08832.207;36075 B08832.190;36075 B08832.208;36128 B08832.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-216081) 67108864, degreeTerms% "07492 1;07493 -\
    1;22494 -1;24809 -2;25337 -1;22828 -1;26683 -2;28963 -1;29681 -1;29764 -2;29949 -1;33126 -1;33\
    238 -2;33885 -1;30312 -1;34870 -2;35168 -1;30647 -1;35648 -2;35869 -1;35897 -1;35941 -2;35986 \
    -1;36021 -1;36075 -2;36128 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01779 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (147327) 67108864, degreeTerms% "01779 1;0178\
    8 -1;04397 -1;04476 -1;07914 -1;08160 -1;07983 -2;08199 -2;11343 -2;11683 -2;11396 -1;1173\
    3 -1;11861 -1;11925 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01788 B08832.145;04397 B08832.129;04476 B08832.222;07914 B08832.131;08160 B08832.132;07983 B08\
    832.133;08199 B08832.134;11343 B08832.135;11683 B08832.136;07983 B08832.137;08199 B08832.223;1\
    1343 B08832.139;11683 B08832.140;11396 B08832.141;11733 B08832.142;11861 B08832.143;11925 B088\
    32.144"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01779 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1260415) 67108864, degreeTerms% "01779 1;01784 \
    -1;04439 -1;04476 -1;08025 -1;08160 -1;08043 -2;08199 -2;11424 -2;11683 -2;11456 -1;11733 -1;1\
    1884 -1;11925 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01784 B08832.145;04439 B08832.224;04476 B08832.222;08025 B08832.156;08160 B08832.132;08043 B08\
    832.225;08199 B08832.134;11424 B08832.158;11683 B08832.136;08043 B08832.147;08199 B08832.223;1\
    1424 B08832.149;11683 B08832.140;11456 B08832.151;11733 B08832.142;11884 B08832.153;11925 B088\
    32.144"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01779 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-795845) 67108864, degreeTerms% "01779 1;01781 -\
    1;07500 -1;07914 -1;08025 -1;08160 -1;10998 -2;11343 -2;11424 -2;11683 -2;11789 -1;11861 -1;11\
    884 -1;11925 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01781 B08832.145;07500 B08832.155;07914 B08832.131;08025 B08832.156;08160 B08832.132;10998 B08\
    832.157;11343 B08832.135;11424 B08832.158;11683 B08832.136;10998 B08832.148;11343 B08832.139;1\
    1424 B08832.149;11683 B08832.140;11789 B08832.152;11861 B08832.143;11884 B08832.153;11925 B088\
    32.144"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01779 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (412677) 67108864, degreeTerms% "01779 1;0178\
    0 -1;07530 -1;07983 -1;08043 -1;08199 -1;10998 -1;11343 -1;11424 -1;11683 -1;11048 -1;1139\
    6 -1;11456 -1;11733 -1;11789 -1;11861 -1;11884 -1;11925 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01780 B08832.226;07530 B08832.227;07983 B08832.133;08043 B08832.225;08199 B08832.134;10998 B08\
    832.157;11343 B08832.135;11424 B08832.158;11683 B08832.136;11048 B08832.150;11396 B08832.141;1\
    1456 B08832.151;11733 B08832.142;11789 B08832.152;11861 B08832.143;11884 B08832.153;11925 B088\
    32.144"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (412677) 67108864, degreeTerms% "01779 1;0178\
    0 -1;07530 -1;07983 -1;08043 -1;08199 -1;10998 -1;11343 -1;11424 -1;11683 -1;11048 -1;1139\
    6 -1;11456 -1;11733 -1;11789 -1;11861 -1;11884 -1;11925 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07497 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-6373) 67108864, degreeTerms% "07497 1;0750\
    2 -1;17087 -1;17531 -1;19466 -1;20391 -1;20244 -1;20675 -1;23737 -1;23937 -1;24811 -2;2533\
    9 -2;26652 -2;28965 -2;29775 -2;29961 -2;33250 -2;33898 -2;34878 -1;35177 -1;35649 -1;3587\
    0 -1;35942 -1;35987 -1;36076 -1;36129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07502 B08832.192;17087 B08832.160;17531 B08832.161;19466 B08832.162;20391 B08832.163;20244 B08\
    832.164;20675 B08832.165;23737 B08832.166;23937 B08832.167;24811 B08832.168;25339 B08832.169;2\
    6652 B08832.170;28965 B08832.171;29775 B08832.172;29961 B08832.173;33250 B08832.174;33898 B088\
    32.175;24811 B08832.176;25339 B08832.177;26652 B08832.178;28965 B08832.179;29775 B08832.180;29\
    961 B08832.181;33250 B08832.182;33898 B08832.183;34878 B08832.184;35177 B08832.185;35649 B0883\
    2.186;35870 B08832.187;35942 B08832.188;35987 B08832.189;36076 B08832.190;36129 B08832.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07497 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1563885) 67108864, degreeTerms% "07497 1;07501 \
    -1;17104 -1;17531 -1;19474 -1;20391 -1;20264 -1;20675 -1;23760 -1;23937 -1;24841 -2;25339 -2;2\
    6663 -2;28965 -2;29799 -2;29961 -2;33277 -2;33898 -2;34892 -1;35177 -1;35660 -1;35870 -1;3595\
    3 -1;35987 -1;36087 -1;36129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07501 B08832.192;17104 B08832.228;17531 B08832.161;19474 B08832.194;20391 B08832.163;20264 B08\
    832.210;20675 B08832.165;23760 B08832.196;23937 B08832.167;24841 B08832.219;25339 B08832.169;2\
    6663 B08832.198;28965 B08832.171;29799 B08832.212;29961 B08832.173;33277 B08832.200;33898 B088\
    32.175;24841 B08832.229;25339 B08832.177;26663 B08832.202;28965 B08832.179;29799 B08832.214;29\
    961 B08832.181;33277 B08832.204;33898 B08832.183;34892 B08832.221;35177 B08832.185;35660 B0883\
    2.206;35870 B08832.187;35953 B08832.216;35987 B08832.189;36087 B08832.208;36129 B08832.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07497 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-469849) 67108864, degreeTerms% "07497 1;07500 \
    -1;17751 -1;19466 -1;19474 -1;20391 -1;23632 -1;23737 -1;23760 -1;23937 -1;22809 -2;26652 -2;2\
    6663 -2;28965 -2;33127 -2;33250 -2;33277 -2;33898 -2;30631 -1;35649 -1;35660 -1;35870 -1;3602\
    2 -1;36076 -1;36087 -1;36129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07500 B08832.192;17751 B08832.193;19466 B08832.162;19474 B08832.194;20391 B08832.163;23632 B08\
    832.195;23737 B08832.166;23760 B08832.196;23937 B08832.167;22809 B08832.197;26652 B08832.170;2\
    6663 B08832.198;28965 B08832.171;33127 B08832.199;33250 B08832.174;33277 B08832.200;33898 B088\
    32.175;22809 B08832.201;26652 B08832.178;26663 B08832.202;28965 B08832.179;33127 B08832.203;33\
    250 B08832.182;33277 B08832.204;33898 B08832.183;30631 B08832.205;35649 B08832.186;35660 B0883\
    2.206;35870 B08832.187;36022 B08832.207;36076 B08832.190;36087 B08832.208;36129 B08832.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07497 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (608165) 67108864, degreeTerms% "07497 1;07499 -\
    1;20018 -1;20244 -1;20264 -1;20675 -1;23632 -1;23737 -1;23760 -1;23937 -1;29682 -2;29775 -2;29\
    799 -2;29961 -2;33127 -2;33250 -2;33277 -2;33898 -2;35898 -1;35942 -1;35953 -1;35987 -1;36022 \
    -1;36076 -1;36087 -1;36129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07499 B08832.192;20018 B08832.209;20244 B08832.164;20264 B08832.210;20675 B08832.165;23632 B08\
    832.195;23737 B08832.166;23760 B08832.196;23937 B08832.167;29682 B08832.230;29775 B08832.172;2\
    9799 B08832.212;29961 B08832.173;33127 B08832.199;33250 B08832.174;33277 B08832.200;33898 B088\
    32.175;29682 B08832.231;29775 B08832.180;29799 B08832.214;29961 B08832.181;33127 B08832.203;33\
    250 B08832.182;33277 B08832.204;33898 B08832.183;35898 B08832.215;35942 B08832.188;35953 B0883\
    2.216;35987 B08832.189;36022 B08832.207;36076 B08832.190;36087 B08832.208;36129 B08832.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07497 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-75549) 67108864, degreeTerms% "07497 1;07498 -\
    1;22483 -1;24811 -1;24841 -1;25339 -1;22809 -1;26652 -1;26663 -1;28965 -1;29682 -1;29775 -1;29\
    799 -1;29961 -1;33127 -1;33250 -1;33277 -1;33898 -1;30302 -1;34878 -1;34892 -1;35177 -1;30631 \
    -1;35649 -1;35660 -1;35870 -1;35898 -1;35942 -1;35953 -1;35987 -1;36022 -1;36076 -1;36087 -1;3\
    6129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07498 B08832.217;22483 B08832.218;24811 B08832.168;24841 B08832.219;25339 B08832.169;22809 B08\
    832.197;26652 B08832.170;26663 B08832.198;28965 B08832.171;29682 B08832.230;29775 B08832.172;2\
    9799 B08832.212;29961 B08832.173;33127 B08832.199;33250 B08832.174;33277 B08832.200;33898 B088\
    32.175;30302 B08832.220;34878 B08832.184;34892 B08832.221;35177 B08832.185;30631 B08832.205;35\
    649 B08832.186;35660 B08832.206;35870 B08832.187;35898 B08832.215;35942 B08832.188;35953 B0883\
    2.216;35987 B08832.189;36022 B08832.207;36076 B08832.190;36087 B08832.208;36129 B08832.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-75549) 67108864, degreeTerms% "07497 1;07498 -\
    1;22483 -1;24811 -1;24841 -1;25339 -1;22809 -1;26652 -1;26663 -1;28965 -1;29682 -1;29775 -1;29\
    799 -1;29961 -1;33127 -1;33250 -1;33277 -1;33898 -1;30302 -1;34878 -1;34892 -1;35177 -1;30631 \
    -1;35649 -1;35660 -1;35870 -1;35898 -1;35942 -1;35953 -1;35987 -1;36022 -1;36076 -1;36087 -1;3\
    6129 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01794 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (925199) 67108864, degreeTerms% "01794 1;01804 -\
    1;04403 -1;04481 -1;07927 -1;08172 -1;07925 -1;08170 -1;11349 -1;11689 -1;07989 -1;08204 -1;11\
    356 -1;11696 -1;11354 -1;11694 -1;11866 -1;11930 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01804 B08832.145;04403 B08832.129;04481 B08832.222;07925 B08832.131;08170 B08832.132;07927 B08\
    832.133;08172 B08832.134;11349 B08832.135;11689 B08832.136;07989 B08832.137;08204 B08832.223;1\
    1354 B08832.139;11694 B08832.140;11356 B08832.141;11696 B08832.142;11866 B08832.143;11930 B088\
    32.144"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01794 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (87235) 16777216, degreeTerms% "01794 1;0180\
    0 -1;04445 -1;04481 -1;08032 -1;08172 -1;08030 -1;08170 -1;11430 -1;11689 -1;08049 -1;0820\
    4 -1;11437 -1;11696 -1;11435 -1;11694 -1;11890 -1;11930 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01800 B08832.145;04445 B08832.224;04481 B08832.222;08030 B08832.156;08170 B08832.132;08032 B08\
    832.225;08172 B08832.134;11430 B08832.158;11689 B08832.136;08049 B08832.147;08204 B08832.223;1\
    1435 B08832.149;11694 B08832.140;11437 B08832.151;11696 B08832.142;11890 B08832.153;11930 B088\
    32.144"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08928


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01794 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (296711) 33554432, degreeTerms% "01794 1;0179\
    6 -1;07507 -1;07927 -1;08032 -1;08172 -1;11004 -1;11349 -1;11430 -1;11689 -1;11011 -1;1135\
    6 -1;11437 -1;11696 -1;11795 -1;11866 -1;11890 -1;11930 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01796 B08832.145;07507 B08832.227;07927 B08832.133;08032 B08832.225;08172 B08832.134;11004 B08\
    832.157;11349 B08832.135;11430 B08832.158;11689 B08832.136;11011 B08832.150;11356 B08832.141;1\
    1437 B08832.151;11696 B08832.142;11795 B08832.152;11866 B08832.143;11890 B08832.153;11930 B088\
    32.144"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01794 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1266651) 67108864, degreeTerms% "01794 1;01797 -\
    1;07505 -1;07925 -1;08030 -1;08170 -1;11004 -1;11349 -1;11430 -1;11689 -1;11009 -1;11354 -1;11\
    435 -1;11694 -1;11795 -1;11866 -1;11890 -1;11930 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01797 B08832.145;07505 B08832.155;07925 B08832.131;08030 B08832.156;08170 B08832.132;11004 B08\
    832.157;11349 B08832.135;11430 B08832.158;11689 B08832.136;11009 B08832.148;11354 B08832.139;1\
    1435 B08832.149;11694 B08832.140;11795 B08832.152;11866 B08832.143;11890 B08832.153;11930 B088\
    32.144"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01794 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-137623) 16777216, degreeTerms% "01794 1;01795 -\
    1;07536 -1;07989 -1;08049 -1;08204 -1;11011 -1;11356 -1;11437 -1;11696 -1;11009 -1;11354 -1;11\
    435 -1;11694 -1;11795 -1;11866 -1;11890 -1;11930 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01795 B08832.145;07536 B08832.146;07989 B08832.137;08049 B08832.147;08204 B08832.223;11009 B08\
    832.148;11354 B08832.139;11435 B08832.149;11694 B08832.140;11011 B08832.150;11356 B08832.141;1\
    1437 B08832.151;11696 B08832.142;11795 B08832.152;11866 B08832.143;11890 B08832.153;11930 B088\
    32.144"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1167435) 67108864, degreeTerms% "07503 1;07\
    509 -1;17088 -1;17532 -1;19471 -1;20393 -1;20246 -1;20677 -1;23739 -1;23939 -1;24812 -1;25\
    340 -1;26657 -1;28967 -1;29776 -1;29962 -1;33251 -1;33899 -1;24814 -1;25341 -1;26659 -1;28\
    968 -1;29777 -1;29963 -1;33252 -1;33900 -1;34879 -1;35178 -1;35650 -1;35871 -1;35943 -1;35\
    988 -1;36077 -1;36130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07509 B08832.192;17088 B08832.160;17532 B08832.161;19471 B08832.162;20393 B08832.163;20246 B08\
    832.164;20677 B08832.165;23739 B08832.166;23939 B08832.167;24812 B08832.168;25340 B08832.169;2\
    6657 B08832.170;28967 B08832.171;29776 B08832.172;29962 B08832.173;33251 B08832.174;33899 B088\
    32.175;24814 B08832.176;25341 B08832.177;26659 B08832.178;28968 B08832.179;29777 B08832.180;29\
    963 B08832.181;33252 B08832.182;33900 B08832.183;34879 B08832.184;35178 B08832.185;35650 B0883\
    2.186;35871 B08832.187;35943 B08832.188;35988 B08832.189;36077 B08832.190;36130 B08832.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2695215) 67108864, degreeTerms% "07503 1;07\
    508 -1;17105 -1;17532 -1;19480 -1;20393 -1;20265 -1;20677 -1;23761 -1;23939 -1;24842 -1;25\
    340 -1;26670 -1;28967 -1;29800 -1;29962 -1;33278 -1;33899 -1;24843 -1;25341 -1;26671 -1;28\
    968 -1;29801 -1;29963 -1;33279 -1;33900 -1;34893 -1;35178 -1;35661 -1;35871 -1;35954 -1;35\
    988 -1;36088 -1;36130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07508 B08832.192;17105 B08832.228;17532 B08832.161;19480 B08832.194;20393 B08832.163;20265 B08\
    832.210;20677 B08832.165;23761 B08832.196;23939 B08832.167;24842 B08832.219;25340 B08832.169;2\
    6670 B08832.198;28967 B08832.171;29800 B08832.212;29962 B08832.173;33278 B08832.200;33899 B088\
    32.175;24843 B08832.229;25341 B08832.177;26671 B08832.202;28968 B08832.179;29801 B08832.214;29\
    963 B08832.181;33279 B08832.204;33900 B08832.183;34893 B08832.221;35178 B08832.185;35661 B0883\
    2.206;35871 B08832.187;35954 B08832.216;35988 B08832.189;36088 B08832.208;36130 B08832.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-43733) 1048576, degreeTerms% "07503 1;0750\
    7 -1;17755 -1;19471 -1;19480 -1;20393 -1;23633 -1;23739 -1;23761 -1;23939 -1;22813 -1;2665\
    7 -1;26670 -1;28967 -1;33128 -1;33251 -1;33278 -1;33899 -1;22817 -1;26659 -1;26671 -1;2896\
    8 -1;33129 -1;33252 -1;33279 -1;33900 -1;30635 -1;35650 -1;35661 -1;35871 -1;36023 -1;3607\
    7 -1;36088 -1;36130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07507 B08832.192;17755 B08832.193;19471 B08832.162;19480 B08832.194;20393 B08832.163;23633 B08\
    832.195;23739 B08832.166;23761 B08832.196;23939 B08832.167;22813 B08832.197;26657 B08832.170;2\
    6670 B08832.198;28967 B08832.171;33128 B08832.199;33251 B08832.174;33278 B08832.200;33899 B088\
    32.175;22817 B08832.201;26659 B08832.178;26671 B08832.202;28968 B08832.179;33129 B08832.203;33\
    252 B08832.182;33279 B08832.204;33900 B08832.183;30635 B08832.205;35650 B08832.186;35661 B0883\
    2.206;35871 B08832.187;36023 B08832.207;36077 B08832.190;36088 B08832.208;36130 B08832.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4051) 1048576, degreeTerms% "07503 1;07506 \
    -1;20019 -1;20246 -1;20265 -1;20677 -1;23633 -1;23739 -1;23761 -1;23939 -1;29683 -1;29776 \
    -1;29800 -1;29962 -1;33128 -1;33251 -1;33278 -1;33899 -1;29684 -1;29777 -1;29801 -1;29963 \
    -1;33129 -1;33252 -1;33279 -1;33900 -1;35899 -1;35943 -1;35954 -1;35988 -1;36023 -1;36077 \
    -1;36088 -1;36130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07506 B08832.192;20019 B08832.209;20246 B08832.164;20265 B08832.210;20677 B08832.165;23633 B08\
    832.195;23739 B08832.166;23761 B08832.196;23939 B08832.167;29683 B08832.211;29776 B08832.172;2\
    9800 B08832.212;29962 B08832.173;33128 B08832.199;33251 B08832.174;33278 B08832.200;33899 B088\
    32.175;29684 B08832.231;29777 B08832.180;29801 B08832.214;29963 B08832.181;33129 B08832.203;33\
    252 B08832.182;33279 B08832.204;33900 B08832.183;35899 B08832.215;35943 B08832.188;35954 B0883\
    2.216;35988 B08832.189;36023 B08832.207;36077 B08832.190;36088 B08832.208;36130 B08832.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-915377) 67108864, degreeTerms% "07503 1;07505 -\
    1;22486 -1;24812 -1;24842 -1;25340 -1;22813 -1;26657 -1;26670 -1;28967 -1;29683 -1;29776 -1;29\
    800 -1;29962 -1;33128 -1;33251 -1;33278 -1;33899 -1;30305 -1;34879 -1;34893 -1;35178 -1;30635 \
    -1;35650 -1;35661 -1;35871 -1;35899 -1;35943 -1;35954 -1;35988 -1;36023 -1;36077 -1;36088 -1;3\
    6130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07505 B08832.192;22486 B08832.218;24812 B08832.168;24842 B08832.219;25340 B08832.169;22813 B08\
    832.197;26657 B08832.170;26670 B08832.198;28967 B08832.171;29683 B08832.211;29776 B08832.172;2\
    9800 B08832.212;29962 B08832.173;33128 B08832.199;33251 B08832.174;33278 B08832.200;33899 B088\
    32.175;30305 B08832.220;34879 B08832.184;34893 B08832.221;35178 B08832.185;30635 B08832.205;35\
    650 B08832.186;35661 B08832.206;35871 B08832.187;35899 B08832.215;35943 B08832.188;35954 B0883\
    2.216;35988 B08832.189;36023 B08832.207;36077 B08832.190;36088 B08832.208;36130 B08832.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-81471) 2097152, degreeTerms% "07503 1;0750\
    4 -1;22490 -1;24814 -1;24843 -1;25341 -1;22817 -1;26659 -1;26671 -1;28968 -1;29684 -1;2977\
    7 -1;29801 -1;29963 -1;33129 -1;33252 -1;33279 -1;33900 -1;30305 -1;34879 -1;34893 -1;3517\
    8 -1;30635 -1;35650 -1;35661 -1;35871 -1;35899 -1;35943 -1;35954 -1;35988 -1;36023 -1;3607\
    7 -1;36088 -1;36130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07504 B08832.192;22490 B08832.233;24814 B08832.176;24843 B08832.229;25341 B08832.177;22817 B08\
    832.201;26659 B08832.178;26671 B08832.202;28968 B08832.179;29684 B08832.231;29777 B08832.180;2\
    9801 B08832.214;29963 B08832.181;33129 B08832.203;33252 B08832.182;33279 B08832.204;33900 B088\
    32.183;30305 B08832.220;34879 B08832.184;34893 B08832.221;35178 B08832.185;30635 B08832.205;35\
    650 B08832.186;35661 B08832.206;35871 B08832.187;35899 B08832.215;35943 B08832.188;35954 B0883\
    2.216;35988 B08832.189;36023 B08832.207;36077 B08832.190;36088 B08832.208;36130 B08832.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01811 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-551485) 33554432, degreeTerms% "01811 1;01816 -\
    1;04415 -1;04486 -1;07933 -1;08178 -1;08003 -2;08210 -2;11363 -2;11703 -2;11409 -1;11739 -1;11\
    871 -1;11935 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01816 B08832.128;04415 B08832.129;04486 B08832.222;07933 B08832.131;08178 B08832.132;08003 B08\
    832.133;08210 B08832.134;11363 B08832.135;11703 B08832.136;08003 B08832.137;08210 B08832.223;1\
    1363 B08832.139;11703 B08832.140;11409 B08832.141;11739 B08832.142;11871 B08832.143;11935 B088\
    32.144"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-551485) 33554432, degreeTerms% "01811 1;01816 \
    -1;04415 -1;04486 -1;07933 -1;08178 -1;08003 -2;08210 -2;11363 -2;11703 -2;11409 -1;11739 -1;1\
    1871 -1;11935 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01811 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-79187) 67108864, degreeTerms% "01811 1;01813 -\
    1;07513 -1;07933 -2;08178 -1;11018 -2;11363 -4;11703 -2;11801 -1;11871 -2;11935 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01813 B08832.145;07513 B08832.155;07933 B08832.131;07933 B08832.156;08178 B08832.132;11018 B08\
    832.157;11363 B08832.135;11363 B08832.158;11703 B08832.136;11018 B08832.148;11363 B08832.139;1\
    1363 B08832.149;11703 B08832.140;11801 B08832.152;11871 B08832.143;11871 B08832.153;11935 B088\
    32.144"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01811 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2010073) 67108864, degreeTerms% "01811 1;0\
    1812 -1;07543 -1;08003 -2;08210 -1;11018 -1;11363 -2;11703 -1;11054 -1;11409 -2;11739 -1;1\
    1801 -1;11871 -2;11935 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01812 B08832.226;07543 B08832.227;08003 B08832.133;08003 B08832.225;08210 B08832.134;11018 B08\
    832.157;11363 B08832.135;11363 B08832.158;11703 B08832.136;11054 B08832.150;11409 B08832.141;1\
    1409 B08832.151;11739 B08832.142;11801 B08832.152;11871 B08832.143;11871 B08832.153;11935 B088\
    32.144"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2010073) 67108864, degreeTerms% "01811 1;0\
    1812 -1;07543 -1;08003 -2;08210 -1;11018 -1;11363 -2;11703 -1;11054 -1;11409 -2;11739 -1;1\
    1801 -1;11871 -2;11935 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07510 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-131807) 67108864, degreeTerms% "07510 1;07514 \
    -1;17090 -1;17533 -1;19467 -1;20394 -1;20247 -1;20678 -1;23740 -1;23940 -1;24815 -2;25342 -2;2\
    6653 -2;28969 -2;29778 -2;29964 -2;33253 -2;33901 -2;34880 -1;35179 -1;35651 -1;35872 -1;3594\
    4 -1;35989 -1;36078 -1;36131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07514 B08832.159;17090 B08832.160;17533 B08832.161;19467 B08832.162;20394 B08832.163;20247 B08\
    832.164;20678 B08832.165;23740 B08832.166;23940 B08832.167;24815 B08832.168;25342 B08832.169;2\
    6653 B08832.170;28969 B08832.171;29778 B08832.172;29964 B08832.173;33253 B08832.174;33901 B088\
    32.175;24815 B08832.176;25342 B08832.177;26653 B08832.178;28969 B08832.179;29778 B08832.180;29\
    964 B08832.181;33253 B08832.182;33901 B08832.183;34880 B08832.184;35179 B08832.185;35651 B0883\
    2.186;35872 B08832.187;35944 B08832.188;35989 B08832.189;36078 B08832.190;36131 B08832.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-131807) 67108864, degreeTerms% "07510 1;07514 \
    -1;17090 -1;17533 -1;19467 -1;20394 -1;20247 -1;20678 -1;23740 -1;23940 -1;24815 -2;25342 -2;2\
    6653 -2;28969 -2;29778 -2;29964 -2;33253 -2;33901 -2;34880 -1;35179 -1;35651 -1;35872 -1;3594\
    4 -1;35989 -1;36078 -1;36131 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08944


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07510 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (353795) 67108864, degreeTerms% "07510 1;0751\
    3 -1;17752 -1;19467 -2;20394 -1;23634 -1;23740 -2;23940 -1;22810 -2;26653 -4;28969 -2;3313\
    0 -2;33253 -4;33901 -2;30632 -1;35651 -2;35872 -1;36024 -1;36078 -2;36131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07513 B08832.192;17752 B08832.193;19467 B08832.162;19467 B08832.194;20394 B08832.163;23634 B08\
    832.195;23740 B08832.166;23740 B08832.196;23940 B08832.167;22810 B08832.197;26653 B08832.170;2\
    6653 B08832.198;28969 B08832.171;33130 B08832.199;33253 B08832.174;33253 B08832.200;33901 B088\
    32.175;22810 B08832.201;26653 B08832.178;26653 B08832.202;28969 B08832.179;33130 B08832.203;33\
    253 B08832.182;33253 B08832.204;33901 B08832.183;30632 B08832.205;35651 B08832.186;35651 B0883\
    2.206;35872 B08832.187;36024 B08832.207;36078 B08832.190;36078 B08832.208;36131 B08832.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07510 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1875205) 67108864, degreeTerms% "07510 1;07512 \
    -1;20020 -1;20247 -2;20678 -1;23634 -1;23740 -2;23940 -1;29685 -2;29778 -4;29964 -2;33130 -2;3\
    3253 -4;33901 -2;35900 -1;35944 -2;35989 -1;36024 -1;36078 -2;36131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07512 B08832.192;20020 B08832.209;20247 B08832.164;20247 B08832.210;20678 B08832.165;23634 B08\
    832.195;23740 B08832.166;23740 B08832.196;23940 B08832.167;29685 B08832.230;29778 B08832.172;2\
    9778 B08832.212;29964 B08832.173;33130 B08832.199;33253 B08832.174;33253 B08832.200;33901 B088\
    32.175;29685 B08832.231;29778 B08832.180;29778 B08832.214;29964 B08832.181;33130 B08832.203;33\
    253 B08832.182;33253 B08832.204;33901 B08832.183;35900 B08832.215;35944 B08832.188;35944 B0883\
    2.216;35989 B08832.189;36024 B08832.207;36078 B08832.190;36078 B08832.208;36131 B08832.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07510 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-423731) 16777216, degreeTerms% "07510 1;07511 -\
    1;22484 -1;24815 -2;25342 -1;22810 -1;26653 -2;28969 -1;29685 -1;29778 -2;29964 -1;33130 -1;33\
    253 -2;33901 -1;30303 -1;34880 -2;35179 -1;30632 -1;35651 -2;35872 -1;35900 -1;35944 -2;35989 \
    -1;36024 -1;36078 -2;36131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07511 B08832.217;22484 B08832.218;24815 B08832.168;24815 B08832.219;25342 B08832.169;22810 B08\
    832.197;26653 B08832.170;26653 B08832.198;28969 B08832.171;29685 B08832.230;29778 B08832.172;2\
    9778 B08832.212;29964 B08832.173;33130 B08832.199;33253 B08832.174;33253 B08832.200;33901 B088\
    32.175;30303 B08832.220;34880 B08832.184;34880 B08832.221;35179 B08832.185;30632 B08832.205;35\
    651 B08832.186;35651 B08832.206;35872 B08832.187;35900 B08832.215;35944 B08832.188;35944 B0883\
    2.216;35989 B08832.189;36024 B08832.207;36078 B08832.190;36078 B08832.208;36131 B08832.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-423731) 16777216, degreeTerms% "07510 1;07511 -\
    1;22484 -1;24815 -2;25342 -1;22810 -1;26653 -2;28969 -1;29685 -1;29778 -2;29964 -1;33130 -1;33\
    253 -2;33901 -1;30303 -1;34880 -2;35179 -1;30632 -1;35651 -2;35872 -1;35900 -1;35944 -2;35989 \
    -1;36024 -1;36078 -2;36131 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01822 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4497149) 67108864, degreeTerms% "01822 1;01828 \
    -1;04422 -1;04490 -1;07940 -1;08188 -1;07996 -1;08186 -1;11370 -1;11708 -1;08010 -1;08214 -1;1\
    1377 -1;11714 -1;11402 -1;11712 -1;11878 -1;11940 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01828 B08832.145;04422 B08832.234;04490 B08832.222;07996 B08832.156;08186 B08832.132;07940 B08\
    832.225;08188 B08832.235;11370 B08832.236;11708 B08832.136;08010 B08832.237;08214 B08832.223;1\
    1402 B08832.149;11712 B08832.140;11377 B08832.151;11714 B08832.238;11878 B08832.239;11940 B088\
    32.144"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01822 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-803139) 33554432, degreeTerms% "01822 1;01829 -\
    1;04421 -1;04490 -1;07998 -1;08188 -1;07938 -1;08186 -1;11369 -1;11708 -1;08009 -1;08214 -1;11\
    404 -1;11714 -1;11375 -1;11712 -1;11877 -1;11940 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01829 B08832.240;04421 B08832.129;04490 B08832.222;07938 B08832.131;08186 B08832.132;07998 B08\
    832.133;08188 B08832.235;11369 B08832.135;11708 B08832.136;08009 B08832.137;08214 B08832.223;1\
    1375 B08832.139;11712 B08832.140;11404 B08832.141;11714 B08832.238;11877 B08832.143;11940 B088\
    32.144"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01822 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-665473) 16777216, degreeTerms% "01822 1;01824 -\
    1;07519 -1;07940 -1;07998 -1;08188 -1;11023 -1;11370 -1;11369 -1;11708 -1;11029 -1;11377 -1;11\
    404 -1;11714 -1;11806 -1;11878 -1;11877 -1;11940 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01824 B08832.145;07519 B08832.241;07998 B08832.133;07940 B08832.225;08188 B08832.235;11023 B08\
    832.157;11369 B08832.135;11370 B08832.236;11708 B08832.136;11029 B08832.242;11404 B08832.141;1\
    1377 B08832.151;11714 B08832.238;11806 B08832.152;11877 B08832.143;11878 B08832.239;11940 B088\
    32.144"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01822 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2815035) 67108864, degreeTerms% "01822 1;01825 \
    -1;07517 -1;07996 -1;07938 -1;08186 -1;11023 -1;11370 -1;11369 -1;11708 -1;11027 -1;11402 -1;1\
    1375 -1;11712 -1;11806 -1;11878 -1;11877 -1;11940 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01825 B08832.145;07517 B08832.155;07938 B08832.131;07996 B08832.156;08186 B08832.132;11023 B08\
    832.157;11369 B08832.135;11370 B08832.236;11708 B08832.136;11027 B08832.148;11375 B08832.139;1\
    1402 B08832.149;11712 B08832.140;11806 B08832.152;11877 B08832.143;11878 B08832.239;11940 B088\
    32.144"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01822 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-752129) 16777216, degreeTerms% "01822 1;01823 -\
    1;07548 -1;08010 -1;08009 -1;08214 -1;11029 -1;11377 -1;11404 -1;11714 -1;11027 -1;11402 -1;11\
    375 -1;11712 -1;11806 -1;11878 -1;11877 -1;11940 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01823 B08832.145;07548 B08832.146;08009 B08832.137;08010 B08832.237;08214 B08832.223;11027 B08\
    832.148;11375 B08832.139;11402 B08832.149;11712 B08832.140;11029 B08832.242;11404 B08832.141;1\
    1377 B08832.151;11714 B08832.238;11806 B08832.152;11877 B08832.143;11878 B08832.239;11940 B088\
    32.144"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-723405) 16777216, degreeTerms% "07515 1;07521 -\
    1;17091 -1;17534 -1;19473 -1;20396 -1;20248 -1;20680 -1;23741 -1;23942 -1;24816 -1;25343 -1;26\
    660 -1;28971 -1;29779 -1;29965 -1;33254 -1;33902 -1;24817 -1;25344 -1;26661 -1;28972 -1;29780 \
    -1;29966 -1;33255 -1;33903 -1;34881 -1;35180 -1;35652 -1;35873 -1;35945 -1;35990 -1;36079 -1;3\
    6132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07521 B08832.192;17091 B08832.160;17534 B08832.161;19473 B08832.162;20396 B08832.163;20248 B08\
    832.164;20680 B08832.165;23741 B08832.166;23942 B08832.167;24816 B08832.168;25343 B08832.169;2\
    6660 B08832.170;28971 B08832.171;29779 B08832.172;29965 B08832.173;33254 B08832.174;33902 B088\
    32.175;24817 B08832.176;25344 B08832.177;26661 B08832.178;28972 B08832.179;29780 B08832.180;29\
    966 B08832.181;33255 B08832.182;33903 B08832.183;34881 B08832.184;35180 B08832.185;35652 B0883\
    2.186;35873 B08832.187;35945 B08832.188;35990 B08832.189;36079 B08832.190;36132 B08832.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1025255) 16777216, degreeTerms% "07515 1;0\
    7520 -1;17096 -1;17534 -1;19478 -1;20396 -1;20259 -1;20680 -1;23754 -1;23942 -1;24823 -1;2\
    5343 -1;26667 -1;28971 -1;29786 -1;29965 -1;33262 -1;33902 -1;24836 -1;25344 -1;26669 -1;2\
    8972 -1;29793 -1;29966 -1;33270 -1;33903 -1;34886 -1;35180 -1;35656 -1;35873 -1;35949 -1;3\
    5990 -1;36083 -1;36132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07520 B08832.192;17096 B08832.228;17534 B08832.161;19478 B08832.194;20396 B08832.163;20259 B08\
    832.210;20680 B08832.165;23754 B08832.196;23942 B08832.167;24823 B08832.219;25343 B08832.169;2\
    6667 B08832.198;28971 B08832.171;29786 B08832.212;29965 B08832.173;33262 B08832.200;33902 B088\
    32.175;24836 B08832.229;25344 B08832.177;26669 B08832.202;28972 B08832.179;29793 B08832.214;29\
    966 B08832.181;33270 B08832.204;33903 B08832.183;34886 B08832.221;35180 B08832.185;35656 B0883\
    2.206;35873 B08832.187;35949 B08832.216;35990 B08832.189;36083 B08832.208;36132 B08832.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (570485) 67108864, degreeTerms% "07515 1;07519 -\
    1;17756 -1;19473 -1;19478 -1;20396 -1;23635 -1;23741 -1;23754 -1;23942 -1;22814 -1;26660 -1;26\
    667 -1;28971 -1;33131 -1;33254 -1;33262 -1;33902 -1;22818 -1;26661 -1;26669 -1;28972 -1;33132 \
    -1;33255 -1;33270 -1;33903 -1;30636 -1;35652 -1;35656 -1;35873 -1;36025 -1;36079 -1;36083 -1;3\
    6132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07519 B08832.192;17756 B08832.193;19473 B08832.162;19478 B08832.194;20396 B08832.163;23635 B08\
    832.195;23741 B08832.166;23754 B08832.196;23942 B08832.167;22814 B08832.197;26660 B08832.170;2\
    6667 B08832.198;28971 B08832.171;33131 B08832.199;33254 B08832.174;33262 B08832.200;33902 B088\
    32.175;22818 B08832.201;26661 B08832.178;26669 B08832.202;28972 B08832.179;33132 B08832.203;33\
    255 B08832.182;33270 B08832.204;33903 B08832.183;30636 B08832.205;35652 B08832.186;35656 B0883\
    2.206;35873 B08832.187;36025 B08832.207;36079 B08832.190;36083 B08832.208;36132 B08832.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-5182017) 67108864, degreeTerms% "07515 1;0\
    7518 -1;20021 -1;20248 -1;20259 -1;20680 -1;23635 -1;23741 -1;23754 -1;23942 -1;29686 -1;2\
    9779 -1;29786 -1;29965 -1;33131 -1;33254 -1;33262 -1;33902 -1;29687 -1;29780 -1;29793 -1;2\
    9966 -1;33132 -1;33255 -1;33270 -1;33903 -1;35901 -1;35945 -1;35949 -1;35990 -1;36025 -1;3\
    6079 -1;36083 -1;36132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07518 B08832.192;20021 B08832.209;20248 B08832.164;20259 B08832.210;20680 B08832.165;23635 B08\
    832.195;23741 B08832.166;23754 B08832.196;23942 B08832.167;29686 B08832.230;29779 B08832.172;2\
    9786 B08832.212;29965 B08832.173;33131 B08832.199;33254 B08832.174;33262 B08832.200;33902 B088\
    32.175;29687 B08832.231;29780 B08832.180;29793 B08832.214;29966 B08832.181;33132 B08832.203;33\
    255 B08832.182;33270 B08832.204;33903 B08832.183;35901 B08832.215;35945 B08832.188;35949 B0883\
    2.216;35990 B08832.189;36025 B08832.207;36079 B08832.190;36083 B08832.208;36132 B08832.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1401937) 67108864, degreeTerms% "07515 1;0\
    7517 -1;22487 -1;24816 -1;24823 -1;25343 -1;22814 -1;26660 -1;26667 -1;28971 -1;29686 -1;2\
    9779 -1;29786 -1;29965 -1;33131 -1;33254 -1;33262 -1;33902 -1;30306 -1;34881 -1;34886 -1;3\
    5180 -1;30636 -1;35652 -1;35656 -1;35873 -1;35901 -1;35945 -1;35949 -1;35990 -1;36025 -1;3\
    6079 -1;36083 -1;36132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07517 B08832.192;22487 B08832.218;24816 B08832.168;24823 B08832.219;25343 B08832.169;22814 B08\
    832.197;26660 B08832.170;26667 B08832.198;28971 B08832.171;29686 B08832.230;29779 B08832.172;2\
    9786 B08832.212;29965 B08832.173;33131 B08832.199;33254 B08832.174;33262 B08832.200;33902 B088\
    32.175;30306 B08832.220;34881 B08832.184;34886 B08832.221;35180 B08832.185;30636 B08832.205;35\
    652 B08832.186;35656 B08832.206;35873 B08832.187;35901 B08832.215;35945 B08832.188;35949 B0883\
    2.216;35990 B08832.189;36025 B08832.207;36079 B08832.190;36083 B08832.208;36132 B08832.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1855859) 67108864, degreeTerms% "07515 1;0\
    7516 -1;22491 -1;24817 -1;24836 -1;25344 -1;22818 -1;26661 -1;26669 -1;28972 -1;29687 -1;2\
    9780 -1;29793 -1;29966 -1;33132 -1;33255 -1;33270 -1;33903 -1;30306 -1;34881 -1;34886 -1;3\
    5180 -1;30636 -1;35652 -1;35656 -1;35873 -1;35901 -1;35945 -1;35949 -1;35990 -1;36025 -1;3\
    6079 -1;36083 -1;36132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07516 B08832.192;22491 B08832.233;24817 B08832.176;24836 B08832.229;25344 B08832.177;22818 B08\
    832.201;26661 B08832.178;26669 B08832.202;28972 B08832.179;29687 B08832.231;29780 B08832.180;2\
    9793 B08832.214;29966 B08832.181;33132 B08832.203;33255 B08832.182;33270 B08832.204;33903 B088\
    32.183;30306 B08832.220;34881 B08832.184;34886 B08832.221;35180 B08832.185;30636 B08832.205;35\
    652 B08832.186;35656 B08832.206;35873 B08832.187;35901 B08832.215;35945 B08832.188;35949 B0883\
    2.216;35990 B08832.189;36025 B08832.207;36079 B08832.190;36083 B08832.208;36132 B08832.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07522 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-795301) 33554432, degreeTerms% "07522 1;07527 \
    -1;17092 -1;17535 -1;19469 -1;20398 -1;20249 -1;20681 -1;23743 -1;23944 -1;24818 -2;25345 -2;2\
    6655 -2;28974 -2;29783 -2;29969 -2;33259 -2;33907 -2;34883 -1;35182 -1;35653 -1;35874 -1;3594\
    6 -1;35991 -1;36080 -1;36133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07527 B08832.192;17092 B08832.160;17535 B08832.161;19469 B08832.162;20398 B08832.163;20249 B08\
    832.164;20681 B08832.165;23743 B08832.166;23944 B08832.167;24818 B08832.168;25345 B08832.169;2\
    6655 B08832.170;28974 B08832.171;29783 B08832.172;29969 B08832.173;33259 B08832.174;33907 B088\
    32.175;24818 B08832.176;25345 B08832.177;26655 B08832.178;28974 B08832.179;29783 B08832.180;29\
    969 B08832.181;33259 B08832.182;33907 B08832.183;34883 B08832.184;35182 B08832.185;35653 B0883\
    2.186;35874 B08832.187;35946 B08832.188;35991 B08832.189;36080 B08832.190;36133 B08832.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08944
end
end
end
