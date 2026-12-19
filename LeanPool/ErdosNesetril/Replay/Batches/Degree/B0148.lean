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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows08832
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows09600
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P061

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0148 -/
section
/- ENReplay.Batches.Degree.B0148 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09472


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08028 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2378151) 67108864, degreeTerms% "08028 1;08\
    033 -1;17361 -1;17617 -1;20443 -1;20642 -1;20513 -1;20749 -1;23991 -1;24086 -1;25399 -1;25\
    571 -1;29321 -1;29634 -1;30043 -1;30216 -1;34168 -1;34364 -1;25410 -1;25572 -1;29322 -1;29\
    635 -1;30052 -1;30217 -1;34169 -1;34365 -1;35331 -1;35443 -1;36077 -1;36130 -1;36326 -1;36\
    375 -1;36623 -1;36673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08033 B09408.0;17361 B09408.62;17617 B09408.58;20443 B09408.63;20642 B09408.60;20513 B09408.3;\
    20749 B09408.4;23991 B09408.64;24086 B09408.8;25399 B09408.65;25571 B09408.36;29321 B09408.39;\
    29634 B09408.40;30043 B09408.75;30216 B09408.12;34168 B09408.15;34364 B09408.16;25410 B09408.6\
    6;25572 B09408.52;29322 B09408.55;29635 B09408.56;30052 B09408.74;30217 B09408.20;34169 B09408\
    .23;34365 B09408.24;35331 B09408.43;35443 B09408.44;36077 B09408.47;36130 B09408.48;36326 B094\
    08.27;36375 B09408.28;36623 B09408.31;36673 B09408.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08028 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1980033) 33554432, degreeTerms% "08028 1;08\
    032 -1;19480 -1;19994 -1;20443 -1;20642 -1;23761 -1;23902 -1;23991 -1;24086 -1;27916 -1;28\
    062 -1;29321 -1;29634 -1;33635 -1;33804 -1;34168 -1;34364 -1;27917 -1;28063 -1;29322 -1;29\
    635 -1;33636 -1;33805 -1;34169 -1;34365 -1;35808 -1;35853 -1;36077 -1;36130 -1;36509 -1;36\
    581 -1;36623 -1;36673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08032 B09408.0;19480 B09408.67;19994 B09408.59;20443 B09408.63;20642 B09408.60;23761 B09408.5;\
    23902 B09408.6;23991 B09408.64;24086 B09408.8;27916 B09408.37;28062 B09408.61;29321 B09408.39;\
    29634 B09408.40;33635 B09408.13;33804 B09408.14;34168 B09408.15;34364 B09408.16;27917 B09408.5\
    3;28063 B09408.54;29322 B09408.55;29635 B09408.56;33636 B09408.21;33805 B09408.22;34169 B09408\
    .23;34365 B09408.24;35808 B09408.45;35853 B09408.46;36077 B09408.47;36130 B09408.48;36509 B094\
    08.29;36581 B09408.30;36623 B09408.31;36673 B09408.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08028 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-798669) 16777216, degreeTerms% "08028 1;08031 -\
    1;20093 -1;20352 -1;20513 -1;20749 -1;23761 -1;23902 -1;23991 -1;24086 -1;29800 -1;29892 -1;30\
    043 -1;30216 -1;33635 -1;33804 -1;34168 -1;34364 -1;29806 -1;29893 -1;30052 -1;30217 -1;33636 \
    -1;33805 -1;34169 -1;34365 -1;36199 -1;36241 -1;36326 -1;36375 -1;36509 -1;36581 -1;36623 -1;3\
    6673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08031 B09408.0;20093 B09408.1;20352 B09408.2;20513 B09408.3;20749 B09408.4;23761 B09408.5;2390\
    2 B09408.6;23991 B09408.64;24086 B09408.8;29800 B09408.9;29892 B09408.10;30043 B09408.75;3021\
    6 B09408.12;33635 B09408.13;33804 B09408.14;34168 B09408.15;34364 B09408.16;29806 B09408.17;29\
    893 B09408.73;30052 B09408.74;30217 B09408.20;33636 B09408.21;33805 B09408.22;34169 B09408.23;\
    34365 B09408.24;36199 B09408.25;36241 B09408.26;36326 B09408.27;36375 B09408.28;36509 B09408.2\
    9;36581 B09408.30;36623 B09408.31;36673 B09408.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08028 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3631611) 67108864, degreeTerms% "08028 1;08\
    030 -1;24842 -1;25047 -1;25399 -1;25571 -1;27916 -1;28062 -1;29321 -1;29634 -1;29800 -1;29\
    892 -1;30043 -1;30216 -1;33635 -1;33804 -1;34168 -1;34364 -1;35033 -1;35126 -1;35331 -1;35\
    443 -1;35808 -1;35853 -1;36077 -1;36130 -1;36199 -1;36241 -1;36326 -1;36375 -1;36509 -1;36\
    581 -1;36623 -1;36673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08030 B09408.0;24842 B09408.33;25047 B09408.78;25399 B09408.65;25571 B09408.36;27916 B094\
      08.37;28062 B09408.61;29321 B09408.39;29634 B09408.40;29800 B09408.9;29892 B09408.10;300\
      43 B09408.75;30216 B09408.12;33635 B09408.13;33804 B09408.14;34168 B09408.15;34364 B0940\
      8.16;35033 B09408.41;35126 B09408.42;35331 B09408.43;35443 B09408.44;35808 B09408.45;358\
      53 B09408.46;36077 B09408.47;36130 B09408.48;36199 B09408.25;36241 B09408.26;36326 B0940\
      8.27;36375 B09408.28;36509 B09408.29;36581 B09408.30;36623 B09408.31;36673 B09408.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08028 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3425999) 67108864, degreeTerms% "08028 1;08\
    029 -1;24847 -1;25048 -1;25410 -1;25572 -1;27917 -1;28063 -1;29322 -1;29635 -1;29806 -1;29\
    893 -1;30052 -1;30217 -1;33636 -1;33805 -1;34169 -1;34365 -1;35033 -1;35126 -1;35331 -1;35\
    443 -1;35808 -1;35853 -1;36077 -1;36130 -1;36199 -1;36241 -1;36326 -1;36375 -1;36509 -1;36\
    581 -1;36623 -1;36673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08029 B09408.0;24847 B09408.49;25048 B09408.71;25410 B09408.66;25572 B09408.52;27917 B094\
      08.53;28063 B09408.54;29322 B09408.55;29635 B09408.56;29806 B09408.17;29893 B09408.73;30\
      052 B09408.74;30217 B09408.20;33636 B09408.21;33805 B09408.22;34169 B09408.23;34365 B094\
      08.24;35033 B09408.41;35126 B09408.42;35331 B09408.43;35443 B09408.44;35808 B09408.45;35\
      853 B09408.46;36077 B09408.47;36130 B09408.48;36199 B09408.25;36241 B09408.26;36326 B094\
      08.27;36375 B09408.28;36509 B09408.29;36581 B09408.30;36623 B09408.31;36673 B09408.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08035 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1872063) 67108864, degreeTerms% "08035 1;08040 \
    -1;17231 -1;17618 -1;19994 -1;20644 -1;20353 -1;20750 -1;23903 -1;24088 -1;25049 -2;25573 -2;2\
    8063 -2;29637 -2;29896 -2;30220 -2;33809 -2;34369 -2;35128 -1;35445 -1;35856 -1;36133 -1;3624\
    4 -1;36378 -1;36582 -1;36674 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08040 B09408.0;17231 B09408.57;17618 B09408.58;19994 B09408.70;20644 B09408.60;20353 B094\
      08.2;20750 B09408.4;23903 B09408.6;24088 B09408.8;25049 B09408.78;25573 B09408.36;28063 \
      B09408.38;29637 B09408.40;29896 B09408.79;30220 B09408.12;33809 B09408.14;34369 B09408.1\
      6;25049 B09408.71;25573 B09408.52;28063 B09408.72;29637 B09408.56;29896 B09408.73;30220 \
      B09408.20;33809 B09408.22;34369 B09408.24;35128 B09408.42;35445 B09408.44;35856 B09408.4\
      6;36133 B09408.48;36244 B09408.26;36378 B09408.28;36582 B09408.30;36674 B09408.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08035 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (3143) 16777216, degreeTerms% "08035 1;08039 \
    -1;17366 -1;17618 -1;20447 -1;20644 -1;20517 -1;20750 -1;23995 -1;24088 -1;25415 -2;25573 \
    -2;29324 -2;29637 -2;30056 -2;30220 -2;34173 -2;34369 -2;35333 -1;35445 -1;36080 -1;36133 \
    -1;36329 -1;36378 -1;36624 -1;36674 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08039 B09408.0;17366 B09408.62;17618 B09408.58;20447 B09408.63;20644 B09408.60;20517 B09408.3;\
    20750 B09408.4;23995 B09408.64;24088 B09408.8;25415 B09408.65;25573 B09408.36;29324 B09408.39;\
    29637 B09408.40;30056 B09408.75;30220 B09408.12;34173 B09408.15;34369 B09408.16;25415 B09408.6\
    6;25573 B09408.52;29324 B09408.55;29637 B09408.56;30056 B09408.74;30220 B09408.20;34173 B09408\
    .23;34369 B09408.24;35333 B09408.43;35445 B09408.44;36080 B09408.47;36133 B09408.48;36329 B094\
    08.27;36378 B09408.28;36624 B09408.31;36674 B09408.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08035 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-32629) 1048576, degreeTerms% "08035 1;0803\
    8 -1;19475 -1;19994 -1;20447 -1;20644 -1;23762 -1;23903 -1;23995 -1;24088 -1;27915 -2;2806\
    3 -2;29324 -2;29637 -2;33640 -2;33809 -2;34173 -2;34369 -2;35811 -1;35856 -1;36080 -1;3613\
    3 -1;36510 -1;36582 -1;36624 -1;36674 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08038 B09408.0;19475 B09408.67;19994 B09408.70;20447 B09408.63;20644 B09408.60;23762 B09408.5;\
    23903 B09408.6;23995 B09408.64;24088 B09408.8;27915 B09408.37;28063 B09408.38;29324 B09408.39;\
    29637 B09408.40;33640 B09408.13;33809 B09408.14;34173 B09408.15;34369 B09408.16;27915 B09408.5\
    3;28063 B09408.72;29324 B09408.55;29637 B09408.56;33640 B09408.21;33809 B09408.22;34173 B09408\
    .23;34369 B09408.24;35811 B09408.45;35856 B09408.46;36080 B09408.47;36133 B09408.48;36510 B094\
    08.29;36582 B09408.30;36624 B09408.31;36674 B09408.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08035 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-179207) 16777216, degreeTerms% "08035 1;08037 -\
    1;20094 -1;20353 -1;20517 -1;20750 -1;23762 -1;23903 -1;23995 -1;24088 -1;29808 -2;29896 -2;30\
    056 -2;30220 -2;33640 -2;33809 -2;34173 -2;34369 -2;36202 -1;36244 -1;36329 -1;36378 -1;36510 \
    -1;36582 -1;36624 -1;36674 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08037 B09408.0;20094 B09408.1;20353 B09408.2;20517 B09408.3;20750 B09408.4;23762 B09408.5;2390\
    3 B09408.6;23995 B09408.64;24088 B09408.8;29808 B09408.9;29896 B09408.79;30056 B09408.75;3022\
    0 B09408.12;33640 B09408.13;33809 B09408.14;34173 B09408.15;34369 B09408.16;29808 B09408.17;29\
    896 B09408.73;30056 B09408.74;30220 B09408.20;33640 B09408.21;33809 B09408.22;34173 B09408.23;\
    34369 B09408.24;36202 B09408.25;36244 B09408.26;36329 B09408.27;36378 B09408.28;36510 B09408.2\
    9;36582 B09408.30;36624 B09408.31;36674 B09408.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08035 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-408645) 33554432, degreeTerms% "08035 1;08036 -\
    1;24849 -1;25049 -1;25415 -1;25573 -1;27915 -1;28063 -1;29324 -1;29637 -1;29808 -1;29896 -1;30\
    056 -1;30220 -1;33640 -1;33809 -1;34173 -1;34369 -1;35035 -1;35128 -1;35333 -1;35445 -1;35811 \
    -1;35856 -1;36080 -1;36133 -1;36202 -1;36244 -1;36329 -1;36378 -1;36510 -1;36582 -1;36624 -1;3\
    6674 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08036 B09408.68;24849 B09408.33;25049 B09408.78;25415 B09408.65;25573 B09408.36;27915 B09408.3\
    7;28063 B09408.38;29324 B09408.39;29637 B09408.40;29808 B09408.9;29896 B09408.79;30056 B09408.\
    75;30220 B09408.12;33640 B09408.13;33809 B09408.14;34173 B09408.15;34369 B09408.16;35035 B0940\
    8.41;35128 B09408.42;35333 B09408.43;35445 B09408.44;35811 B09408.45;35856 B09408.46;36080 B09\
    408.47;36133 B09408.48;36202 B09408.25;36244 B09408.26;36329 B09408.27;36378 B09408.28;36510 B\
    09408.29;36582 B09408.30;36624 B09408.31;36674 B09408.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-408645) 33554432, degreeTerms% "08035 1;08\
    036 -1;24849 -1;25049 -1;25415 -1;25573 -1;27915 -1;28063 -1;29324 -1;29637 -1;29808 -1;29\
    896 -1;30056 -1;30220 -1;33640 -1;33809 -1;34173 -1;34369 -1;35035 -1;35128 -1;35333 -1;35\
    445 -1;35811 -1;35856 -1;36080 -1;36133 -1;36202 -1;36244 -1;36329 -1;36378 -1;36510 -1;36\
    582 -1;36624 -1;36674 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08041 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-498773) 33554432, degreeTerms% "08041 1;08\
    047 -1;17232 -1;17619 -1;19995 -1;20649 -1;20355 -1;20752 -1;23905 -1;24090 -1;25046 -1;25\
    575 -1;28065 -1;29645 -1;29891 -1;30221 -1;33810 -1;34370 -1;25051 -1;25580 -1;28070 -1;29\
    650 -1;29897 -1;30226 -1;33816 -1;34376 -1;35129 -1;35446 -1;35857 -1;36134 -1;36245 -1;36\
    379 -1;36583 -1;36675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08047 B09408.0;17232 B09408.57;17619 B09408.58;19995 B09408.59;20649 B09408.60;20355 B094\
      08.2;20752 B09408.4;23905 B09408.6;24090 B09408.8;25046 B09408.34;25575 B09408.36;28065 \
      B09408.61;29645 B09408.40;29891 B09408.10;30221 B09408.12;33810 B09408.14;34370 B09408.1\
      6;25051 B09408.71;25580 B09408.52;28070 B09408.54;29650 B09408.56;29897 B09408.18;30226 \
      B09408.20;33816 B09408.22;34376 B09408.24;35129 B09408.42;35446 B09408.44;35857 B09408.4\
      6;36134 B09408.48;36245 B09408.26;36379 B09408.28;36583 B09408.30;36675 B09408.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08041 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-692347) 67108864, degreeTerms% "08041 1;08\
    046 -1;17367 -1;17619 -1;20455 -1;20649 -1;20526 -1;20752 -1;24005 -1;24090 -1;25398 -1;25\
    575 -1;29332 -1;29645 -1;30042 -1;30221 -1;34174 -1;34370 -1;25422 -1;25580 -1;29337 -1;29\
    650 -1;30058 -1;30226 -1;34180 -1;34376 -1;35334 -1;35446 -1;36081 -1;36134 -1;36330 -1;36\
    379 -1;36625 -1;36675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08046 B09408.0;17367 B09408.62;17619 B09408.58;20455 B09408.63;20649 B09408.60;20526 B09408.3;\
    20752 B09408.4;24005 B09408.64;24090 B09408.8;25398 B09408.65;25575 B09408.36;29332 B09408.39;\
    29645 B09408.40;30042 B09408.75;30221 B09408.12;34174 B09408.15;34370 B09408.16;25422 B09408.6\
    6;25580 B09408.52;29337 B09408.55;29650 B09408.56;30058 B09408.74;30226 B09408.20;34180 B09408\
    .23;34376 B09408.24;35334 B09408.43;35446 B09408.44;36081 B09408.47;36134 B09408.48;36330 B094\
    08.27;36379 B09408.28;36625 B09408.31;36675 B09408.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08041 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-128511) 8388608, degreeTerms% "08041 1;08045 -\
    1;19503 -1;19995 -1;20455 -1;20649 -1;23765 -1;23905 -1;24005 -1;24090 -1;27928 -1;28065 -1;29\
    332 -1;29645 -1;33641 -1;33810 -1;34174 -1;34370 -1;27931 -1;28070 -1;29337 -1;29650 -1;33647 \
    -1;33816 -1;34180 -1;34376 -1;35812 -1;35857 -1;36081 -1;36134 -1;36511 -1;36583 -1;36625 -1;3\
    6675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08045 B09408.0;19503 B09408.67;19995 B09408.59;20455 B09408.63;20649 B09408.60;23765 B09408.5;\
    23905 B09408.6;24005 B09408.64;24090 B09408.8;27928 B09408.37;28065 B09408.61;29332 B09408.39;\
    29645 B09408.40;33641 B09408.13;33810 B09408.14;34174 B09408.15;34370 B09408.16;27931 B09408.5\
    3;28070 B09408.54;29337 B09408.55;29650 B09408.56;33647 B09408.21;33816 B09408.22;34180 B09408\
    .23;34376 B09408.24;35812 B09408.45;35857 B09408.46;36081 B09408.47;36134 B09408.48;36511 B094\
    08.29;36583 B09408.30;36625 B09408.31;36675 B09408.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08041 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-657293) 33554432, degreeTerms% "08041 1;08\
    044 -1;20096 -1;20355 -1;20526 -1;20752 -1;23765 -1;23905 -1;24005 -1;24090 -1;29799 -1;29\
    891 -1;30042 -1;30221 -1;33641 -1;33810 -1;34174 -1;34370 -1;29810 -1;29897 -1;30058 -1;30\
    226 -1;33647 -1;33816 -1;34180 -1;34376 -1;36203 -1;36245 -1;36330 -1;36379 -1;36511 -1;36\
    583 -1;36625 -1;36675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08044 B09408.0;20096 B09408.1;20355 B09408.2;20526 B09408.3;20752 B09408.4;23765 B09408.5;2390\
    5 B09408.6;24005 B09408.64;24090 B09408.8;29799 B09408.9;29891 B09408.10;30042 B09408.75;3022\
    1 B09408.12;33641 B09408.13;33810 B09408.14;34174 B09408.15;34370 B09408.16;29810 B09408.17;29\
    897 B09408.18;30058 B09408.74;30226 B09408.20;33647 B09408.21;33816 B09408.22;34180 B09408.23;\
    34376 B09408.24;36203 B09408.25;36245 B09408.26;36330 B09408.27;36379 B09408.28;36511 B09408.2\
    9;36583 B09408.30;36625 B09408.31;36675 B09408.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08041 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1074921) 67108864, degreeTerms% "08041 1;0\
    8043 -1;24841 -1;25046 -1;25398 -1;25575 -1;27928 -1;28065 -1;29332 -1;29645 -1;29799 -1;2\
    9891 -1;30042 -1;30221 -1;33641 -1;33810 -1;34174 -1;34370 -1;35036 -1;35129 -1;35334 -1;3\
    5446 -1;35812 -1;35857 -1;36081 -1;36134 -1;36203 -1;36245 -1;36330 -1;36379 -1;36511 -1;3\
    6583 -1;36625 -1;36675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08043 B09408.0;24841 B09408.33;25046 B09408.34;25398 B09408.65;25575 B09408.36;27928 B094\
      08.37;28065 B09408.61;29332 B09408.39;29645 B09408.40;29799 B09408.9;29891 B09408.10;300\
      42 B09408.75;30221 B09408.12;33641 B09408.13;33810 B09408.14;34174 B09408.15;34370 B0940\
      8.16;35036 B09408.41;35129 B09408.42;35334 B09408.43;35446 B09408.44;35812 B09408.45;358\
      57 B09408.46;36081 B09408.47;36134 B09408.48;36203 B09408.25;36245 B09408.26;36330 B0940\
      8.27;36379 B09408.28;36511 B09408.29;36583 B09408.30;36625 B09408.31;36675 B09408.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09488


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08041 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-889445) 67108864, degreeTerms% "08041 1;08042 -\
    1;24850 -1;25051 -1;25422 -1;25580 -1;27931 -1;28070 -1;29337 -1;29650 -1;29810 -1;29897 -1;30\
    058 -1;30226 -1;33647 -1;33816 -1;34180 -1;34376 -1;35036 -1;35129 -1;35334 -1;35446 -1;35812 \
    -1;35857 -1;36081 -1;36134 -1;36203 -1;36245 -1;36330 -1;36379 -1;36511 -1;36583 -1;36625 -1;3\
    6675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08042 B09408.0;24850 B09408.49;25051 B09408.71;25422 B09408.66;25580 B09408.52;27931 B094\
      08.53;28070 B09408.54;29337 B09408.55;29650 B09408.56;29810 B09408.17;29897 B09408.18;30\
      058 B09408.74;30226 B09408.20;33647 B09408.21;33816 B09408.22;34180 B09408.23;34376 B094\
      08.24;35036 B09408.41;35129 B09408.42;35334 B09408.43;35446 B09408.44;35812 B09408.45;35\
      857 B09408.46;36081 B09408.47;36134 B09408.48;36203 B09408.25;36245 B09408.26;36330 B094\
      08.27;36379 B09408.28;36511 B09408.29;36583 B09408.30;36625 B09408.31;36675 B09408.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08048 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1990613) 67108864, degreeTerms% "08048 1;08053 \
    -1;17233 -1;17620 -1;19996 -1;20650 -1;20356 -1;20753 -1;23906 -1;24091 -1;25048 -2;25577 -2;2\
    8066 -2;29646 -2;29893 -2;30222 -2;33811 -2;34371 -2;35130 -1;35447 -1;35858 -1;36135 -1;3624\
    6 -1;36380 -1;36584 -1;36676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08053 B09408.0;17233 B09408.57;17620 B09408.58;19996 B09408.59;20650 B09408.60;20356 B094\
      08.2;20753 B09408.4;23906 B09408.6;24091 B09408.8;25048 B09408.34;25577 B09408.36;28066 \
      B09408.61;29646 B09408.40;29893 B09408.10;30222 B09408.12;33811 B09408.14;34371 B09408.1\
      6;25048 B09408.50;25577 B09408.52;28066 B09408.54;29646 B09408.56;29893 B09408.18;30222 \
      B09408.20;33811 B09408.22;34371 B09408.24;35130 B09408.42;35447 B09408.44;35858 B09408.4\
      6;36135 B09408.48;36246 B09408.26;36380 B09408.28;36584 B09408.30;36676 B09408.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08048 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1335307) 67108864, degreeTerms% "08048 1;08052 \
    -1;17368 -1;17620 -1;20456 -1;20650 -1;20527 -1;20753 -1;24006 -1;24091 -1;25401 -2;25577 -2;2\
    9333 -2;29646 -2;30044 -2;30222 -2;34175 -2;34371 -2;35335 -1;35447 -1;36082 -1;36135 -1;3633\
    1 -1;36380 -1;36626 -1;36676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08052 B09408.0;17368 B09408.62;17620 B09408.58;20456 B09408.63;20650 B09408.60;20527 B09408.3;\
    20753 B09408.4;24006 B09408.64;24091 B09408.8;25401 B09408.65;25577 B09408.36;29333 B09408.39;\
    29646 B09408.40;30044 B09408.75;30222 B09408.12;34175 B09408.15;34371 B09408.16;25401 B09408.6\
    6;25577 B09408.52;29333 B09408.55;29646 B09408.56;30044 B09408.74;30222 B09408.20;34175 B09408\
    .23;34371 B09408.24;35335 B09408.43;35447 B09408.44;36082 B09408.47;36135 B09408.48;36331 B094\
    08.27;36380 B09408.28;36626 B09408.31;36676 B09408.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08048 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-505213) 16777216, degreeTerms% "08048 1;08051 -\
    1;19504 -1;19996 -1;20456 -1;20650 -1;23766 -1;23906 -1;24006 -1;24091 -1;27929 -2;28066 -2;29\
    333 -2;29646 -2;33642 -2;33811 -2;34175 -2;34371 -2;35813 -1;35858 -1;36082 -1;36135 -1;36512 \
    -1;36584 -1;36626 -1;36676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08051 B09408.0;19504 B09408.67;19996 B09408.59;20456 B09408.63;20650 B09408.60;23766 B09408.5;\
    23906 B09408.6;24006 B09408.64;24091 B09408.8;27929 B09408.37;28066 B09408.61;29333 B09408.39;\
    29646 B09408.40;33642 B09408.13;33811 B09408.14;34175 B09408.15;34371 B09408.16;27929 B09408.5\
    3;28066 B09408.54;29333 B09408.55;29646 B09408.56;33642 B09408.21;33811 B09408.22;34175 B09408\
    .23;34371 B09408.24;35813 B09408.45;35858 B09408.46;36082 B09408.47;36135 B09408.48;36512 B094\
    08.29;36584 B09408.30;36626 B09408.31;36676 B09408.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08048 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-532723) 16777216, degreeTerms% "08048 1;08050 -\
    1;20097 -1;20356 -1;20527 -1;20753 -1;23766 -1;23906 -1;24006 -1;24091 -1;29801 -2;29893 -2;30\
    044 -2;30222 -2;33642 -2;33811 -2;34175 -2;34371 -2;36204 -1;36246 -1;36331 -1;36380 -1;36512 \
    -1;36584 -1;36626 -1;36676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08050 B09408.0;20097 B09408.1;20356 B09408.2;20527 B09408.3;20753 B09408.4;23766 B09408.5;2390\
    6 B09408.6;24006 B09408.64;24091 B09408.8;29801 B09408.9;29893 B09408.10;30044 B09408.75;3022\
    2 B09408.12;33642 B09408.13;33811 B09408.14;34175 B09408.15;34371 B09408.16;29801 B09408.17;29\
    893 B09408.18;30044 B09408.74;30222 B09408.20;33642 B09408.21;33811 B09408.22;34175 B09408.23;\
    34371 B09408.24;36204 B09408.25;36246 B09408.26;36331 B09408.27;36380 B09408.28;36512 B09408.2\
    9;36584 B09408.30;36626 B09408.31;36676 B09408.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08048 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1652009) 67108864, degreeTerms% "08048 1;08\
    049 -1;24843 -1;25048 -1;25401 -1;25577 -1;27929 -1;28066 -1;29333 -1;29646 -1;29801 -1;29\
    893 -1;30044 -1;30222 -1;33642 -1;33811 -1;34175 -1;34371 -1;35037 -1;35130 -1;35335 -1;35\
    447 -1;35813 -1;35858 -1;36082 -1;36135 -1;36204 -1;36246 -1;36331 -1;36380 -1;36512 -1;36\
    584 -1;36626 -1;36676 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08049 B09408.68;24843 B09408.33;25048 B09408.34;25401 B09408.65;25577 B09408.36;27929 B09408.3\
    7;28066 B09408.61;29333 B09408.39;29646 B09408.40;29801 B09408.9;29893 B09408.10;30044 B09408.\
    75;30222 B09408.12;33642 B09408.13;33811 B09408.14;34175 B09408.15;34371 B09408.16;35037 B0940\
    8.41;35130 B09408.42;35335 B09408.43;35447 B09408.44;35813 B09408.45;35858 B09408.46;36082 B09\
    408.47;36135 B09408.48;36204 B09408.25;36246 B09408.26;36331 B09408.27;36380 B09408.28;36512 B\
    09408.29;36584 B09408.30;36626 B09408.31;36676 B09408.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1652009) 67108864, degreeTerms% "08048 1;08\
    049 -1;24843 -1;25048 -1;25401 -1;25577 -1;27929 -1;28066 -1;29333 -1;29646 -1;29801 -1;29\
    893 -1;30044 -1;30222 -1;33642 -1;33811 -1;34175 -1;34371 -1;35037 -1;35130 -1;35335 -1;35\
    447 -1;35813 -1;35858 -1;36082 -1;36135 -1;36204 -1;36246 -1;36331 -1;36380 -1;36512 -1;36\
    584 -1;36626 -1;36676 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08054 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1283415) 33554432, degreeTerms% "08054 1;08\
    060 -1;17234 -1;17621 -1;19997 -1;20652 -1;20357 -1;20754 -1;23907 -1;24093 -1;25050 -1;25\
    578 -1;28068 -1;29648 -1;29895 -1;30225 -1;33815 -1;34375 -1;25052 -1;25581 -1;28071 -1;29\
    652 -1;29899 -1;30229 -1;33820 -1;34380 -1;35133 -1;35450 -1;35861 -1;36138 -1;36249 -1;36\
    383 -1;36585 -1;36677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08060 B09408.0;17234 B09408.57;17621 B09408.58;19997 B09408.59;20652 B09408.60;20357 B094\
      08.2;20754 B09408.4;23907 B09408.6;24093 B09408.8;25050 B09408.34;25578 B09408.36;28068 \
      B09408.61;29648 B09408.40;29895 B09408.10;30225 B09408.12;33815 B09408.14;34375 B09408.1\
      6;25052 B09408.71;25581 B09408.52;28071 B09408.54;29652 B09408.56;29899 B09408.18;30229 \
      B09408.20;33820 B09408.22;34380 B09408.24;35133 B09408.42;35450 B09408.44;35861 B09408.4\
      6;36138 B09408.48;36249 B09408.26;36383 B09408.28;36585 B09408.30;36677 B09408.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08054 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2705641) 33554432, degreeTerms% "08054 1;08\
    059 -1;17374 -1;17621 -1;20459 -1;20652 -1;20532 -1;20754 -1;24009 -1;24093 -1;25407 -1;25\
    578 -1;29335 -1;29648 -1;30049 -1;30225 -1;34179 -1;34375 -1;25425 -1;25581 -1;29339 -1;29\
    652 -1;30061 -1;30229 -1;34184 -1;34380 -1;35338 -1;35450 -1;36086 -1;36138 -1;36335 -1;36\
    383 -1;36627 -1;36677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08059 B09408.0;17374 B09408.62;17621 B09408.58;20459 B09408.63;20652 B09408.60;20532 B09408.3;\
    20754 B09408.4;24009 B09408.64;24093 B09408.8;25407 B09408.65;25578 B09408.36;29335 B09408.39;\
    29648 B09408.40;30049 B09408.75;30225 B09408.12;34179 B09408.15;34375 B09408.16;25425 B09408.6\
    6;25581 B09408.52;29339 B09408.55;29652 B09408.56;30061 B09408.74;30229 B09408.20;34184 B09408\
    .23;34380 B09408.24;35338 B09408.43;35450 B09408.44;36086 B09408.47;36138 B09408.48;36335 B094\
    08.27;36383 B09408.28;36627 B09408.31;36677 B09408.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08054 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-613923) 67108864, degreeTerms% "08054 1;08058 -\
    1;19486 -1;19997 -1;20459 -1;20652 -1;23767 -1;23907 -1;24009 -1;24093 -1;27925 -1;28068 -1;29\
    335 -1;29648 -1;33646 -1;33815 -1;34179 -1;34375 -1;27926 -1;28071 -1;29339 -1;29652 -1;33651 \
    -1;33820 -1;34184 -1;34380 -1;35817 -1;35861 -1;36086 -1;36138 -1;36513 -1;36585 -1;36627 -1;3\
    6677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08058 B09408.0;19486 B09408.67;19997 B09408.59;20459 B09408.63;20652 B09408.60;23767 B09408.5;\
    23907 B09408.6;24009 B09408.64;24093 B09408.8;27925 B09408.37;28068 B09408.61;29335 B09408.39;\
    29648 B09408.40;33646 B09408.13;33815 B09408.14;34179 B09408.15;34375 B09408.16;27926 B09408.5\
    3;28071 B09408.54;29339 B09408.55;29652 B09408.56;33651 B09408.21;33820 B09408.22;34184 B09408\
    .23;34380 B09408.24;35817 B09408.45;35861 B09408.46;36086 B09408.47;36138 B09408.48;36513 B094\
    08.29;36585 B09408.30;36627 B09408.31;36677 B09408.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08054 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2233081) 67108864, degreeTerms% "08054 1;0\
    8057 -1;20098 -1;20357 -1;20532 -1;20754 -1;23767 -1;23907 -1;24009 -1;24093 -1;29803 -1;2\
    9895 -1;30049 -1;30225 -1;33646 -1;33815 -1;34179 -1;34375 -1;29812 -1;29899 -1;30061 -1;3\
    0229 -1;33651 -1;33820 -1;34184 -1;34380 -1;36208 -1;36249 -1;36335 -1;36383 -1;36513 -1;3\
    6585 -1;36627 -1;36677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08057 B09408.0;20098 B09408.1;20357 B09408.2;20532 B09408.3;20754 B09408.4;23767 B09408.5;2390\
    7 B09408.6;24009 B09408.64;24093 B09408.8;29803 B09408.9;29895 B09408.10;30049 B09408.75;3022\
    5 B09408.12;33646 B09408.13;33815 B09408.14;34179 B09408.15;34375 B09408.16;29812 B09408.17;29\
    899 B09408.18;30061 B09408.74;30229 B09408.20;33651 B09408.21;33820 B09408.22;34184 B09408.23;\
    34380 B09408.24;36208 B09408.25;36249 B09408.26;36335 B09408.27;36383 B09408.28;36513 B09408.2\
    9;36585 B09408.30;36627 B09408.31;36677 B09408.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08054 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1045175) 67108864, degreeTerms% "08054 1;0\
    8056 -1;24845 -1;25050 -1;25407 -1;25578 -1;27925 -1;28068 -1;29335 -1;29648 -1;29803 -1;2\
    9895 -1;30049 -1;30225 -1;33646 -1;33815 -1;34179 -1;34375 -1;35040 -1;35133 -1;35338 -1;3\
    5450 -1;35817 -1;35861 -1;36086 -1;36138 -1;36208 -1;36249 -1;36335 -1;36383 -1;36513 -1;3\
    6585 -1;36627 -1;36677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08056 B09408.0;24845 B09408.33;25050 B09408.34;25407 B09408.65;25578 B09408.36;27925 B094\
      08.37;28068 B09408.61;29335 B09408.39;29648 B09408.40;29803 B09408.9;29895 B09408.10;300\
      49 B09408.75;30225 B09408.12;33646 B09408.13;33815 B09408.14;34179 B09408.15;34375 B0940\
      8.16;35040 B09408.41;35133 B09408.42;35338 B09408.43;35450 B09408.44;35817 B09408.45;358\
      61 B09408.46;36086 B09408.47;36138 B09408.48;36208 B09408.25;36249 B09408.26;36335 B0940\
      8.27;36383 B09408.28;36513 B09408.29;36585 B09408.30;36627 B09408.31;36677 B09408.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08054 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-889637) 67108864, degreeTerms% "08054 1;08\
    055 -1;24852 -1;25052 -1;25425 -1;25581 -1;27926 -1;28071 -1;29339 -1;29652 -1;29812 -1;29\
    899 -1;30061 -1;30229 -1;33651 -1;33820 -1;34184 -1;34380 -1;35040 -1;35133 -1;35338 -1;35\
    450 -1;35817 -1;35861 -1;36086 -1;36138 -1;36208 -1;36249 -1;36335 -1;36383 -1;36513 -1;36\
    585 -1;36627 -1;36677 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08055 B09408.0;24852 B09408.49;25052 B09408.71;25425 B09408.66;25581 B09408.52;27926 B094\
      08.53;28071 B09408.54;29339 B09408.55;29652 B09408.56;29812 B09408.17;29899 B09408.18;30\
      061 B09408.74;30229 B09408.20;33651 B09408.21;33820 B09408.22;34184 B09408.23;34380 B094\
      08.24;35040 B09408.41;35133 B09408.42;35338 B09408.43;35450 B09408.44;35817 B09408.45;35\
      861 B09408.46;36086 B09408.47;36138 B09408.48;36208 B09408.25;36249 B09408.26;36335 B094\
      08.27;36383 B09408.28;36513 B09408.29;36585 B09408.30;36627 B09408.31;36677 B09408.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08061 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1401357) 67108864, degreeTerms% "08061 1;0\
    8066 -1;17235 -1;17622 -1;19995 -1;20655 -1;20359 -1;20755 -1;23909 -1;24096 -1;25053 -2;2\
    5583 -2;28070 -2;29657 -2;29902 -2;30235 -2;33830 -2;34390 -2;35137 -1;35454 -1;35862 -1;3\
    6139 -1;36250 -1;36384 -1;36586 -1;36678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08066 B09408.0;17235 B09408.57;17622 B09408.58;19995 B09408.70;20655 B09408.60;20359 B094\
      08.2;20755 B09408.4;23909 B09408.6;24096 B09408.8;25053 B09408.78;25583 B09408.36;28070 \
      B09408.38;29657 B09408.40;29902 B09408.10;30235 B09408.12;33830 B09408.14;34390 B09408.1\
      6;25053 B09408.71;25583 B09408.52;28070 B09408.72;29657 B09408.56;29902 B09408.18;30235 \
      B09408.20;33830 B09408.22;34390 B09408.24;35137 B09408.42;35454 B09408.44;35862 B09408.4\
      6;36139 B09408.48;36250 B09408.26;36384 B09408.28;36586 B09408.30;36678 B09408.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08061 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1066219) 67108864, degreeTerms% "08061 1;0\
    8065 -1;17390 -1;17622 -1;20461 -1;20655 -1;20547 -1;20755 -1;24012 -1;24096 -1;25426 -2;2\
    5583 -2;29344 -2;29657 -2;30065 -2;30235 -2;34194 -2;34390 -2;35342 -1;35454 -1;36093 -1;3\
    6139 -1;36342 -1;36384 -1;36628 -1;36678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08065 B09408.0;17390 B09408.62;17622 B09408.58;20461 B09408.63;20655 B09408.60;20547 B09408.3;\
    20755 B09408.4;24012 B09408.64;24096 B09408.8;25426 B09408.35;25583 B09408.36;29344 B09408.39;\
    29657 B09408.40;30065 B09408.75;30235 B09408.12;34194 B09408.15;34390 B09408.16;25426 B09408.5\
    1;25583 B09408.52;29344 B09408.55;29657 B09408.56;30065 B09408.74;30235 B09408.20;34194 B09408\
    .23;34390 B09408.24;35342 B09408.43;35454 B09408.44;36093 B09408.47;36139 B09408.48;36342 B094\
    08.27;36384 B09408.28;36628 B09408.31;36678 B09408.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08061 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1269345) 67108864, degreeTerms% "08061 1;0\
    8064 -1;19481 -1;19995 -1;20461 -1;20655 -1;23770 -1;23909 -1;24012 -1;24096 -1;27924 -2;2\
    8070 -2;29344 -2;29657 -2;33661 -2;33830 -2;34194 -2;34390 -2;35824 -1;35862 -1;36093 -1;3\
    6139 -1;36514 -1;36586 -1;36628 -1;36678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08064 B09408.0;19481 B09408.67;19995 B09408.70;20461 B09408.63;20655 B09408.60;23770 B09408.5;\
    23909 B09408.6;24012 B09408.64;24096 B09408.8;27924 B09408.37;28070 B09408.38;29344 B09408.39;\
    29657 B09408.40;33661 B09408.13;33830 B09408.14;34194 B09408.15;34390 B09408.16;27924 B09408.5\
    3;28070 B09408.72;29344 B09408.55;29657 B09408.56;33661 B09408.21;33830 B09408.22;34194 B09408\
    .23;34390 B09408.24;35824 B09408.45;35862 B09408.46;36093 B09408.47;36139 B09408.48;36514 B094\
    08.29;36586 B09408.30;36628 B09408.31;36678 B09408.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09488
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09504


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08061 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2097821) 67108864, degreeTerms% "08061 1;08063 \
    -1;20100 -1;20359 -1;20547 -1;20755 -1;23770 -1;23909 -1;24012 -1;24096 -1;29817 -2;29902 -2;3\
    0065 -2;30235 -2;33661 -2;33830 -2;34194 -2;34390 -2;36215 -1;36250 -1;36342 -1;36384 -1;3651\
    4 -1;36586 -1;36628 -1;36678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08063 B09408.0;20100 B09408.1;20359 B09408.2;20547 B09408.3;20755 B09408.4;23770 B09408.5;2390\
    9 B09408.6;24012 B09408.64;24096 B09408.8;29817 B09408.9;29902 B09408.10;30065 B09408.75;3023\
    5 B09408.12;33661 B09408.13;33830 B09408.14;34194 B09408.15;34390 B09408.16;29817 B09408.17;29\
    902 B09408.18;30065 B09408.74;30235 B09408.20;33661 B09408.21;33830 B09408.22;34194 B09408.23;\
    34390 B09408.24;36215 B09408.25;36250 B09408.26;36342 B09408.27;36384 B09408.28;36514 B09408.2\
    9;36586 B09408.30;36628 B09408.31;36678 B09408.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08061 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-224647) 33554432, degreeTerms% "08061 1;08062 -\
    1;24855 -1;25053 -1;25426 -1;25583 -1;27924 -1;28070 -1;29344 -1;29657 -1;29817 -1;29902 -1;30\
    065 -1;30235 -1;33661 -1;33830 -1;34194 -1;34390 -1;35044 -1;35137 -1;35342 -1;35454 -1;35824 \
    -1;35862 -1;36093 -1;36139 -1;36215 -1;36250 -1;36342 -1;36384 -1;36514 -1;36586 -1;36628 -1;3\
    6678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08062 B09408.68;24855 B09408.33;25053 B09408.78;25426 B09408.35;25583 B09408.36;27924 B09408.3\
    7;28070 B09408.38;29344 B09408.39;29657 B09408.40;29817 B09408.9;29902 B09408.10;30065 B09408.\
    75;30235 B09408.12;33661 B09408.13;33830 B09408.14;34194 B09408.15;34390 B09408.16;35044 B0940\
    8.41;35137 B09408.42;35342 B09408.43;35454 B09408.44;35824 B09408.45;35862 B09408.46;36093 B09\
    408.47;36139 B09408.48;36215 B09408.25;36250 B09408.26;36342 B09408.27;36384 B09408.28;36514 B\
    09408.29;36586 B09408.30;36628 B09408.31;36678 B09408.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-224647) 33554432, degreeTerms% "08061 1;08062 -\
    1;24855 -1;25053 -1;25426 -1;25583 -1;27924 -1;28070 -1;29344 -1;29657 -1;29817 -1;29902 -1;30\
    065 -1;30235 -1;33661 -1;33830 -1;34194 -1;34390 -1;35044 -1;35137 -1;35342 -1;35454 -1;35824 \
    -1;35862 -1;36093 -1;36139 -1;36215 -1;36250 -1;36342 -1;36384 -1;36514 -1;36586 -1;36628 -1;3\
    6678 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08067 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (377543) 16777216, degreeTerms% "08067 1;0807\
    2 -1;17391 -1;17623 -1;20550 -1;20757 -1;20559 -1;20764 -1;24016 -1;24098 -1;25489 -2;2558\
    6 -2;30067 -2;30236 -2;30100 -2;30249 -2;34470 -2;34604 -2;35505 -1;35588 -1;36464 -1;3659\
    8 -1;36473 -1;36607 -1;36698 -1;36746 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08072 B09408.80;17391 B09408.81;17623 B09408.82;20550 B09408.83;20757 B09408.84;20559 B09408.8\
    5;20764 B09408.86;24016 B09408.87;24098 B09408.88;25489 B09408.89;25586 B09408.90;30067 B09408\
    .91;30236 B09408.92;30100 B09408.93;30249 B09408.94;34470 B09408.95;34604 B09408.96;25489 B094\
    08.97;25586 B09408.98;30067 B09408.99;30236 B09408.100;30100 B09408.101;30249 B09408.102;3447\
    0 B09408.103;34604 B09408.104;35505 B09408.105;35588 B09408.106;36464 B09408.107;36598 B09408.\
    108;36473 B09408.109;36607 B09408.110;36698 B09408.111;36746 B09408.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08067 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2196179) 67108864, degreeTerms% "08067 1;08071 \
    -1;17410 -1;17623 -1;20582 -1;20757 -1;20587 -1;20764 -1;24039 -1;24098 -1;25517 -2;25586 -2;3\
    0117 -2;30236 -2;30130 -2;30249 -2;34497 -2;34604 -2;35521 -1;35588 -1;36491 -1;36598 -1;3649\
    7 -1;36607 -1;36716 -1;36746 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08071 B09408.80;17410 B09408.113;17623 B09408.82;20582 B09408.114;20757 B09408.84;20587 B09408\
    .115;20764 B09408.86;24039 B09408.116;24098 B09408.88;25517 B09408.117;25586 B09408.90;30117 B\
    09408.118;30236 B09408.92;30130 B09408.119;30249 B09408.94;34497 B09408.120;34604 B09408.96;25\
    517 B09408.121;25586 B09408.98;30117 B09408.122;30236 B09408.100;30130 B09408.123;30249 B09408\
    .102;34497 B09408.124;34604 B09408.104;35521 B09408.125;35588 B09408.106;36491 B09408.126;3659\
    8 B09408.108;36497 B09408.127;36607 B09408.110;36716 B09408.128;36746 B09408.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08067 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (612951) 67108864, degreeTerms% "08067 1;0807\
    0 -1;20362 -1;20550 -1;20582 -1;20757 -1;23913 -1;24016 -1;24039 -1;24098 -1;29904 -2;3006\
    7 -2;30117 -2;30236 -2;34391 -2;34470 -2;34497 -2;34604 -2;36385 -1;36464 -1;36491 -1;3659\
    8 -1;36679 -1;36698 -1;36716 -1;36746 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08070 B09408.80;20362 B09408.129;20550 B09408.83;20582 B09408.114;20757 B09408.84;23913 B09408\
    .130;24016 B09408.87;24039 B09408.116;24098 B09408.88;29904 B09408.131;30067 B09408.91;30117 B\
    09408.118;30236 B09408.92;34391 B09408.132;34470 B09408.95;34497 B09408.120;34604 B09408.96;29\
    904 B09408.133;30067 B09408.99;30117 B09408.122;30236 B09408.100;34391 B09408.134;34470 B09408\
    .103;34497 B09408.124;34604 B09408.104;36385 B09408.135;36464 B09408.107;36491 B09408.126;3659\
    8 B09408.108;36679 B09408.136;36698 B09408.111;36716 B09408.128;36746 B09408.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08067 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-189171) 33554432, degreeTerms% "08067 1;08069 -\
    1;20370 -1;20559 -1;20587 -1;20764 -1;23913 -1;24016 -1;24039 -1;24098 -1;29924 -2;30100 -2;30\
    130 -2;30249 -2;34391 -2;34470 -2;34497 -2;34604 -2;36394 -1;36473 -1;36497 -1;36607 -1;36679 \
    -1;36698 -1;36716 -1;36746 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08069 B09408.80;20370 B09408.137;20559 B09408.85;20587 B09408.115;20764 B09408.86;23913 B09408\
    .130;24016 B09408.87;24039 B09408.116;24098 B09408.88;29924 B09408.138;30100 B09408.93;30130 B\
    09408.119;30249 B09408.94;34391 B09408.132;34470 B09408.95;34497 B09408.120;34604 B09408.96;29\
    924 B09408.139;30100 B09408.101;30130 B09408.123;30249 B09408.102;34391 B09408.134;34470 B0940\
    8.103;34497 B09408.124;34604 B09408.104;36394 B09408.140;36473 B09408.109;36497 B09408.127;366\
    07 B09408.110;36679 B09408.136;36698 B09408.111;36716 B09408.128;36746 B09408.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08067 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (735337) 67108864, degreeTerms% "08067 1;0806\
    8 -1;25318 -1;25489 -1;25517 -1;25586 -1;29904 -1;30067 -1;30117 -1;30236 -1;29924 -1;3010\
    0 -1;30130 -1;30249 -1;34391 -1;34470 -1;34497 -1;34604 -1;35455 -1;35505 -1;35521 -1;3558\
    8 -1;36385 -1;36464 -1;36491 -1;36598 -1;36394 -1;36473 -1;36497 -1;36607 -1;36679 -1;3669\
    8 -1;36716 -1;36746 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08068 B09408.141;25318 B09408.142;25489 B09408.89;25517 B09408.117;25586 B09408.90;29904 B0940\
    8.131;30067 B09408.91;30117 B09408.118;30236 B09408.92;29924 B09408.138;30100 B09408.93;30130 \
    B09408.119;30249 B09408.94;34391 B09408.132;34470 B09408.95;34497 B09408.120;34604 B09408.96;3\
    5455 B09408.143;35505 B09408.105;35521 B09408.125;35588 B09408.106;36385 B09408.135;36464 B094\
    08.107;36491 B09408.126;36598 B09408.108;36394 B09408.140;36473 B09408.109;36497 B09408.127;36\
    607 B09408.110;36679 B09408.136;36698 B09408.111;36716 B09408.128;36746 B09408.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (735337) 67108864, degreeTerms% "08067 1;0806\
    8 -1;25318 -1;25489 -1;25517 -1;25586 -1;29904 -1;30067 -1;30117 -1;30236 -1;29924 -1;3010\
    0 -1;30130 -1;30249 -1;34391 -1;34470 -1;34497 -1;34604 -1;35455 -1;35505 -1;35521 -1;3558\
    8 -1;36385 -1;36464 -1;36491 -1;36598 -1;36394 -1;36473 -1;36497 -1;36607 -1;36679 -1;3669\
    8 -1;36716 -1;36746 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08073 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (70081) 4194304, degreeTerms% "08073 1;08077 -1;1\
    7392 -1;17624 -1;20551 -2;20758 -2;24017 -1;24099 -1;25490 -2;25588 -2;30070 -4;30239 -4;3447\
    1 -2;34605 -2;35506 -1;35589 -1;36465 -2;36599 -2;36699 -1;36747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08077 B09408.80;17392 B09408.81;17624 B09408.82;20551 B09408.83;20758 B09408.84;20551 B09408.8\
    5;20758 B09408.86;24017 B09408.87;24099 B09408.88;25490 B09408.89;25588 B09408.90;30070 B09408\
    .91;30239 B09408.92;30070 B09408.93;30239 B09408.144;34471 B09408.95;34605 B09408.96;25490 B09\
    408.97;25588 B09408.98;30070 B09408.99;30239 B09408.100;30070 B09408.101;30239 B09408.145;3447\
    1 B09408.103;34605 B09408.104;35506 B09408.105;35589 B09408.106;36465 B09408.107;36599 B09408.\
    108;36465 B09408.109;36599 B09408.110;36699 B09408.111;36747 B09408.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08073 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4468583) 67108864, degreeTerms% "08073 1;0\
    8076 -1;17411 -1;17624 -1;20583 -2;20758 -2;24040 -1;24099 -1;25518 -2;25588 -2;30119 -4;3\
    0239 -4;34498 -2;34605 -2;35522 -1;35589 -1;36492 -2;36599 -2;36717 -1;36747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08076 B09408.80;17411 B09408.113;17624 B09408.82;20583 B09408.114;20758 B09408.84;20583 B09408\
    .115;20758 B09408.86;24040 B09408.116;24099 B09408.88;25518 B09408.117;25588 B09408.90;30119 B\
    09408.118;30239 B09408.92;30119 B09408.119;30239 B09408.144;34498 B09408.120;34605 B09408.96;2\
    5518 B09408.121;25588 B09408.98;30119 B09408.122;30239 B09408.100;30119 B09408.123;30239 B0940\
    8.145;34498 B09408.124;34605 B09408.104;35522 B09408.125;35589 B09408.106;36492 B09408.126;365\
    99 B09408.108;36492 B09408.127;36599 B09408.110;36717 B09408.128;36747 B09408.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08073 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-838295) 67108864, degreeTerms% "08073 1;08075 \
    -1;20363 -1;20551 -1;20583 -1;20758 -1;23914 -1;24017 -1;24040 -1;24099 -1;29906 -2;30070 -2;3\
    0119 -2;30239 -2;34392 -2;34471 -2;34498 -2;34605 -2;36386 -1;36465 -1;36492 -1;36599 -1;3668\
    0 -1;36699 -1;36717 -1;36747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08075 B09408.146;20363 B09408.129;20551 B09408.83;20583 B09408.114;20758 B09408.84;23914 B0940\
    8.130;24017 B09408.87;24040 B09408.116;24099 B09408.88;29906 B09408.131;30070 B09408.91;30119 \
    B09408.118;30239 B09408.92;34392 B09408.132;34471 B09408.95;34498 B09408.120;34605 B09408.96;2\
    9906 B09408.133;30070 B09408.99;30119 B09408.122;30239 B09408.100;34392 B09408.134;34471 B0940\
    8.103;34498 B09408.124;34605 B09408.104;36386 B09408.135;36465 B09408.107;36492 B09408.126;365\
    99 B09408.108;36680 B09408.136;36699 B09408.111;36717 B09408.128;36747 B09408.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-838295) 67108864, degreeTerms% "08073 1;08075 \
    -1;20363 -1;20551 -1;20583 -1;20758 -1;23914 -1;24017 -1;24040 -1;24099 -1;29906 -2;30070 -2;3\
    0119 -2;30239 -2;34392 -2;34471 -2;34498 -2;34605 -2;36386 -1;36465 -1;36492 -1;36599 -1;3668\
    0 -1;36699 -1;36717 -1;36747 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08073 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-370803) 67108864, degreeTerms% "08073 1;08074 \
    -1;25319 -1;25490 -1;25518 -1;25588 -1;29906 -2;30070 -2;30119 -2;30239 -2;34392 -1;34471 -1;3\
    4498 -1;34605 -1;35456 -1;35506 -1;35522 -1;35589 -1;36386 -2;36465 -2;36492 -2;36599 -2;3668\
    0 -1;36699 -1;36717 -1;36747 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08074 B09408.141;25319 B09408.142;25490 B09408.89;25518 B09408.117;25588 B09408.90;29906 B0940\
    8.131;30070 B09408.91;30119 B09408.118;30239 B09408.92;29906 B09408.138;30070 B09408.93;30119 \
    B09408.119;30239 B09408.144;34392 B09408.132;34471 B09408.95;34498 B09408.120;34605 B09408.96;\
    35456 B09408.143;35506 B09408.105;35522 B09408.125;35589 B09408.106;36386 B09408.135;36465 B09\
    408.107;36492 B09408.126;36599 B09408.108;36386 B09408.140;36465 B09408.109;36492 B09408.127;3\
    6599 B09408.110;36680 B09408.136;36699 B09408.111;36717 B09408.128;36747 B09408.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-370803) 67108864, degreeTerms% "08073 1;08074 \
    -1;25319 -1;25490 -1;25518 -1;25588 -1;29906 -2;30070 -2;30119 -2;30239 -2;34392 -1;34471 -1;3\
    4498 -1;34605 -1;35456 -1;35506 -1;35522 -1;35589 -1;36386 -2;36465 -2;36492 -2;36599 -2;3668\
    0 -1;36699 -1;36717 -1;36747 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08078 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (911429) 33554432, degreeTerms% "08078 1;08084 -\
    1;17393 -1;17625 -1;20553 -1;20759 -1;20561 -1;20766 -1;24019 -1;24100 -1;25481 -1;25587 -1;30\
    069 -1;30238 -1;30091 -1;30250 -1;34472 -1;34606 -1;25492 -1;25589 -1;30071 -1;30240 -1;30101 \
    -1;30251 -1;34473 -1;34607 -1;35507 -1;35590 -1;36466 -1;36600 -1;36474 -1;36608 -1;36700 -1;3\
    6748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08084 B09408.80;17393 B09408.81;17625 B09408.82;20553 B09408.83;20759 B09408.84;20561 B09408.8\
    5;20766 B09408.86;24019 B09408.87;24100 B09408.88;25481 B09408.89;25587 B09408.147;30069 B0940\
    8.91;30238 B09408.92;30091 B09408.93;30250 B09408.144;34472 B09408.95;34606 B09408.96;25492 B0\
    9408.97;25589 B09408.98;30071 B09408.99;30240 B09408.100;30101 B09408.101;30251 B09408.102;344\
    73 B09408.103;34607 B09408.104;35507 B09408.105;35590 B09408.106;36466 B09408.107;36600 B09408\
    .108;36474 B09408.109;36608 B09408.110;36700 B09408.111;36748 B09408.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09504
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09520


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08078 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-383127) 8388608, degreeTerms% "08078 1;0808\
    3 -1;17412 -1;17625 -1;20584 -1;20759 -1;20588 -1;20766 -1;24041 -1;24100 -1;25513 -1;2558\
    7 -1;30118 -1;30238 -1;30125 -1;30250 -1;34499 -1;34606 -1;25519 -1;25589 -1;30120 -1;3024\
    0 -1;30131 -1;30251 -1;34500 -1;34607 -1;35523 -1;35590 -1;36493 -1;36600 -1;36498 -1;3660\
    8 -1;36718 -1;36748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08083 B09408.80;17412 B09408.113;17625 B09408.82;20584 B09408.114;20759 B09408.84;20588 B09408\
    .115;20766 B09408.86;24041 B09408.116;24100 B09408.88;25513 B09408.117;25587 B09408.147;30118 \
    B09408.118;30238 B09408.92;30125 B09408.119;30250 B09408.144;34499 B09408.120;34606 B09408.96;\
    25519 B09408.121;25589 B09408.98;30120 B09408.122;30240 B09408.100;30131 B09408.123;30251 B094\
    08.102;34500 B09408.124;34607 B09408.104;35523 B09408.125;35590 B09408.106;36493 B09408.126;36\
    600 B09408.108;36498 B09408.127;36608 B09408.110;36718 B09408.128;36748 B09408.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08078 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-690267) 33554432, degreeTerms% "08078 1;08082 -\
    1;20364 -1;20553 -1;20584 -1;20759 -1;23915 -1;24019 -1;24041 -1;24100 -1;29905 -1;30069 -1;30\
    118 -1;30238 -1;34393 -1;34472 -1;34499 -1;34606 -1;29907 -1;30071 -1;30120 -1;30240 -1;34394 \
    -1;34473 -1;34500 -1;34607 -1;36387 -1;36466 -1;36493 -1;36600 -1;36681 -1;36700 -1;36718 -1;3\
    6748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08082 B09408.80;20364 B09408.129;20553 B09408.83;20584 B09408.114;20759 B09408.84;23915 B09408\
    .130;24019 B09408.87;24041 B09408.116;24100 B09408.88;29905 B09408.131;30069 B09408.91;30118 B\
    09408.118;30238 B09408.92;34393 B09408.132;34472 B09408.95;34499 B09408.120;34606 B09408.96;29\
    907 B09408.133;30071 B09408.99;30120 B09408.122;30240 B09408.100;34394 B09408.134;34473 B09408\
    .103;34500 B09408.124;34607 B09408.104;36387 B09408.135;36466 B09408.107;36493 B09408.126;3660\
    0 B09408.108;36681 B09408.136;36700 B09408.111;36718 B09408.128;36748 B09408.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08078 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-126829) 4194304, degreeTerms% "08078 1;0808\
    1 -1;20371 -1;20561 -1;20588 -1;20766 -1;23915 -1;24019 -1;24041 -1;24100 -1;29916 -1;3009\
    1 -1;30125 -1;30250 -1;34393 -1;34472 -1;34499 -1;34606 -1;29925 -1;30101 -1;30131 -1;3025\
    1 -1;34394 -1;34473 -1;34500 -1;34607 -1;36395 -1;36474 -1;36498 -1;36608 -1;36681 -1;3670\
    0 -1;36718 -1;36748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08081 B09408.80;20371 B09408.137;20561 B09408.85;20588 B09408.115;20766 B09408.86;23915 B09408\
    .130;24019 B09408.87;24041 B09408.116;24100 B09408.88;29916 B09408.138;30091 B09408.93;30125 B\
    09408.119;30250 B09408.144;34393 B09408.132;34472 B09408.95;34499 B09408.120;34606 B09408.96;2\
    9925 B09408.139;30101 B09408.101;30131 B09408.123;30251 B09408.102;34394 B09408.134;34473 B094\
    08.103;34500 B09408.124;34607 B09408.104;36395 B09408.140;36474 B09408.109;36498 B09408.127;36\
    608 B09408.110;36681 B09408.136;36700 B09408.111;36718 B09408.128;36748 B09408.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08078 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-386227) 33554432, degreeTerms% "08078 1;08080 -\
    1;25311 -1;25481 -1;25513 -1;25587 -1;29905 -1;30069 -1;30118 -1;30238 -1;29916 -1;30091 -1;30\
    125 -1;30250 -1;34393 -1;34472 -1;34499 -1;34606 -1;35457 -1;35507 -1;35523 -1;35590 -1;36387 \
    -1;36466 -1;36493 -1;36600 -1;36395 -1;36474 -1;36498 -1;36608 -1;36681 -1;36700 -1;36718 -1;3\
    6748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08080 B09408.80;25311 B09408.142;25481 B09408.89;25513 B09408.117;25587 B09408.147;29905 B0940\
    8.131;30069 B09408.91;30118 B09408.118;30238 B09408.92;29916 B09408.138;30091 B09408.93;30125 \
    B09408.119;30250 B09408.144;34393 B09408.132;34472 B09408.95;34499 B09408.120;34606 B09408.96;\
    35457 B09408.143;35507 B09408.105;35523 B09408.125;35590 B09408.106;36387 B09408.135;36466 B09\
    408.107;36493 B09408.126;36600 B09408.108;36395 B09408.140;36474 B09408.109;36498 B09408.127;3\
    6608 B09408.110;36681 B09408.136;36700 B09408.111;36718 B09408.128;36748 B09408.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08078 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-399209) 8388608, degreeTerms% "08078 1;0807\
    9 -1;25320 -1;25492 -1;25519 -1;25589 -1;29907 -1;30071 -1;30120 -1;30240 -1;29925 -1;3010\
    1 -1;30131 -1;30251 -1;34394 -1;34473 -1;34500 -1;34607 -1;35457 -1;35507 -1;35523 -1;3559\
    0 -1;36387 -1;36466 -1;36493 -1;36600 -1;36395 -1;36474 -1;36498 -1;36608 -1;36681 -1;3670\
    0 -1;36718 -1;36748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08079 B09408.80;25320 B09408.148;25492 B09408.97;25519 B09408.121;25589 B09408.98;29907 B09408\
    .133;30071 B09408.99;30120 B09408.122;30240 B09408.100;29925 B09408.139;30101 B09408.101;3013\
    1 B09408.123;30251 B09408.102;34394 B09408.134;34473 B09408.103;34500 B09408.124;34607 B09408.\
    104;35457 B09408.143;35507 B09408.105;35523 B09408.125;35590 B09408.106;36387 B09408.135;3646\
    6 B09408.107;36493 B09408.126;36600 B09408.108;36395 B09408.140;36474 B09408.109;36498 B09408.\
    127;36608 B09408.110;36681 B09408.136;36700 B09408.111;36718 B09408.128;36748 B09408.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08085 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-245443) 67108864, degreeTerms% "08085 1;08089 -\
    1;17395 -1;17626 -1;20554 -1;20760 -1;20563 -1;20767 -1;24020 -1;24101 -1;25494 -2;25590 -2;30\
    072 -2;30241 -2;30104 -2;30252 -2;34474 -2;34608 -2;35508 -1;35591 -1;36467 -1;36601 -1;36476 \
    -1;36609 -1;36704 -1;36749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08089 B09408.149;17395 B09408.81;17626 B09408.82;20554 B09408.83;20760 B09408.84;20563 B09408.\
    85;20767 B09408.86;24020 B09408.87;24101 B09408.88;25494 B09408.89;25590 B09408.90;30072 B0940\
    8.91;30241 B09408.92;30104 B09408.93;30252 B09408.94;34474 B09408.95;34608 B09408.96;25494 B09\
    408.97;25590 B09408.98;30072 B09408.99;30241 B09408.100;30104 B09408.101;30252 B09408.102;3447\
    4 B09408.103;34608 B09408.104;35508 B09408.105;35591 B09408.106;36467 B09408.107;36601 B09408.\
    108;36476 B09408.109;36609 B09408.110;36704 B09408.111;36749 B09408.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-245443) 67108864, degreeTerms% "08085 1;08089 -\
    1;17395 -1;17626 -1;20554 -1;20760 -1;20563 -1;20767 -1;24020 -1;24101 -1;25494 -2;25590 -2;30\
    072 -2;30241 -2;30104 -2;30252 -2;34474 -2;34608 -2;35508 -1;35591 -1;36467 -1;36601 -1;36476 \
    -1;36609 -1;36704 -1;36749 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08085 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-989825) 67108864, degreeTerms% "08085 1;08088 -\
    1;20365 -1;20554 -2;20760 -1;23916 -1;24020 -2;24101 -1;29908 -2;30072 -4;30241 -2;34395 -2;34\
    474 -4;34608 -2;36388 -1;36467 -2;36601 -1;36682 -1;36704 -2;36749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08088 B09408.80;20365 B09408.129;20554 B09408.83;20554 B09408.114;20760 B09408.84;23916 B09408\
    .130;24020 B09408.87;24020 B09408.116;24101 B09408.88;29908 B09408.131;30072 B09408.91;30072 B\
    09408.118;30241 B09408.92;34395 B09408.132;34474 B09408.95;34474 B09408.120;34608 B09408.96;29\
    908 B09408.133;30072 B09408.99;30072 B09408.122;30241 B09408.100;34395 B09408.134;34474 B09408\
    .103;34474 B09408.124;34608 B09408.104;36388 B09408.135;36467 B09408.107;36467 B09408.126;3660\
    1 B09408.108;36682 B09408.136;36704 B09408.111;36704 B09408.128;36749 B09408.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08085 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (57959) 8388608, degreeTerms% "08085 1;08087 -1;2\
    0372 -1;20563 -2;20767 -1;23916 -1;24020 -2;24101 -1;29926 -2;30104 -4;30252 -2;34395 -2;3447\
    4 -4;34608 -2;36396 -1;36476 -2;36609 -1;36682 -1;36704 -2;36749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08087 B09408.80;20372 B09408.137;20563 B09408.85;20563 B09408.115;20767 B09408.86;23916 B09408\
    .130;24020 B09408.87;24020 B09408.116;24101 B09408.88;29926 B09408.138;30104 B09408.93;30104 B\
    09408.119;30252 B09408.94;34395 B09408.132;34474 B09408.95;34474 B09408.120;34608 B09408.96;29\
    926 B09408.139;30104 B09408.101;30104 B09408.123;30252 B09408.102;34395 B09408.134;34474 B0940\
    8.103;34474 B09408.124;34608 B09408.104;36396 B09408.140;36476 B09408.109;36476 B09408.127;366\
    09 B09408.110;36682 B09408.136;36704 B09408.111;36704 B09408.128;36749 B09408.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08085 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-122029) 8388608, degreeTerms% "08085 1;0808\
    6 -1;25321 -1;25494 -2;25590 -1;29908 -1;30072 -2;30241 -1;29926 -1;30104 -2;30252 -1;3439\
    5 -1;34474 -2;34608 -1;35458 -1;35508 -2;35591 -1;36388 -1;36467 -2;36601 -1;36396 -1;3647\
    6 -2;36609 -1;36682 -1;36704 -2;36749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08086 B09408.141;25321 B09408.142;25494 B09408.89;25494 B09408.117;25590 B09408.90;29908 B0940\
    8.131;30072 B09408.91;30072 B09408.118;30241 B09408.92;29926 B09408.138;30104 B09408.93;30104 \
    B09408.119;30252 B09408.94;34395 B09408.132;34474 B09408.95;34474 B09408.120;34608 B09408.96;3\
    5458 B09408.143;35508 B09408.105;35508 B09408.125;35591 B09408.106;36388 B09408.135;36467 B094\
    08.107;36467 B09408.126;36601 B09408.108;36396 B09408.140;36476 B09408.109;36476 B09408.127;36\
    609 B09408.110;36682 B09408.136;36704 B09408.111;36704 B09408.128;36749 B09408.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-122029) 8388608, degreeTerms% "08085 1;08086 -\
    1;25321 -1;25494 -2;25590 -1;29908 -1;30072 -2;30241 -1;29926 -1;30104 -2;30252 -1;34395 -1;34\
    474 -2;34608 -1;35458 -1;35508 -2;35591 -1;36388 -1;36467 -2;36601 -1;36396 -1;36476 -2;36609 \
    -1;36682 -1;36704 -2;36749 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08090 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1368073) 67108864, degreeTerms% "08090 1;0\
    8093 -1;17396 -1;17627 -1;20555 -1;20761 -2;20562 -1;24021 -1;24102 -1;25495 -2;25592 -2;3\
    0074 -2;30244 -4;30102 -2;34475 -2;34609 -2;35509 -1;35592 -1;36468 -1;36602 -2;36475 -1;3\
    6705 -1;36750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08093 B09408.150;17396 B09408.81;17627 B09408.82;20555 B09408.83;20761 B09408.84;20562 B09408.\
    85;20761 B09408.151;24021 B09408.87;24102 B09408.88;25495 B09408.89;25592 B09408.90;30074 B094\
    08.91;30244 B09408.92;30102 B09408.93;30244 B09408.152;34475 B09408.95;34609 B09408.96;25495 B\
    09408.97;25592 B09408.98;30074 B09408.99;30244 B09408.100;30102 B09408.101;30244 B09408.153;34\
    475 B09408.103;34609 B09408.104;35509 B09408.105;35592 B09408.106;36468 B09408.107;36602 B0940\
    8.108;36475 B09408.109;36602 B09408.154;36705 B09408.111;36750 B09408.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08090 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1368073) 67108864, degreeTerms% "08090 1;0\
    8093 -1;17396 -1;17627 -1;20562 -1;20761 -2;20555 -1;24021 -1;24102 -1;25495 -2;25592 -2;3\
    0102 -2;30244 -4;30074 -2;34475 -2;34609 -2;35509 -1;35592 -1;36475 -1;36602 -2;36468 -1;3\
    6705 -1;36750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08093 B09408.150;17396 B09408.81;17627 B09408.82;20555 B09408.83;20761 B09408.84;20562 B09408.\
    85;20761 B09408.151;24021 B09408.87;24102 B09408.88;25495 B09408.89;25592 B09408.90;30074 B094\
    08.91;30244 B09408.92;30102 B09408.93;30244 B09408.152;34475 B09408.95;34609 B09408.96;25495 B\
    09408.97;25592 B09408.98;30074 B09408.99;30244 B09408.100;30102 B09408.101;30244 B09408.153;34\
    475 B09408.103;34609 B09408.104;35509 B09408.105;35592 B09408.106;36468 B09408.107;36602 B0940\
    8.108;36475 B09408.109;36602 B09408.154;36705 B09408.111;36750 B09408.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08090 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-38173) 16777216, degreeTerms% "08090 1;08092 -\
    1;20366 -1;20555 -1;20562 -1;20761 -1;23917 -1;24021 -2;24102 -1;29910 -2;30074 -2;30102 -2;30\
    244 -2;34396 -2;34475 -4;34609 -2;36389 -1;36468 -1;36475 -1;36602 -1;36683 -1;36705 -2;36750 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08092 B09408.150;20366 B09408.129;20555 B09408.83;20562 B09408.114;20761 B09408.84;23917 B0940\
    8.130;24021 B09408.87;24021 B09408.155;24102 B09408.88;29910 B09408.131;30074 B09408.91;30102 \
    B09408.118;30244 B09408.92;34396 B09408.132;34475 B09408.95;34475 B09408.156;34609 B09408.96;2\
    9910 B09408.133;30074 B09408.99;30102 B09408.122;30244 B09408.100;34396 B09408.134;34475 B0940\
    8.103;34475 B09408.157;34609 B09408.104;36389 B09408.135;36468 B09408.107;36475 B09408.126;366\
    02 B09408.108;36683 B09408.136;36705 B09408.111;36705 B09408.158;36750 B09408.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08090 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-38173) 16777216, degreeTerms% "08090 1;08092 -\
    1;20366 -1;20562 -1;20555 -1;20761 -1;23917 -1;24021 -2;24102 -1;29910 -2;30102 -2;30074 -2;30\
    244 -2;34396 -2;34475 -4;34609 -2;36389 -1;36475 -1;36468 -1;36602 -1;36683 -1;36705 -2;36750 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08092 B09408.150;20366 B09408.129;20555 B09408.83;20562 B09408.114;20761 B09408.84;23917 B0940\
    8.130;24021 B09408.87;24021 B09408.155;24102 B09408.88;29910 B09408.131;30074 B09408.91;30102 \
    B09408.118;30244 B09408.92;34396 B09408.132;34475 B09408.95;34475 B09408.156;34609 B09408.96;2\
    9910 B09408.133;30074 B09408.99;30102 B09408.122;30244 B09408.100;34396 B09408.134;34475 B0940\
    8.103;34475 B09408.157;34609 B09408.104;36389 B09408.135;36468 B09408.107;36475 B09408.126;366\
    02 B09408.108;36683 B09408.136;36705 B09408.111;36705 B09408.158;36750 B09408.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08090 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-923179) 33554432, degreeTerms% "08090 1;08091 \
    -1;25322 -1;25495 -2;25592 -1;29910 -2;30074 -2;30102 -2;30244 -2;34396 -1;34475 -2;34609 -1;3\
    5459 -1;35509 -2;35592 -1;36389 -2;36468 -2;36475 -2;36602 -2;36683 -1;36705 -2;36750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08091 B09408.141;25322 B09408.142;25495 B09408.89;25495 B09408.159;25592 B09408.90;29910 B0940\
    8.131;30074 B09408.91;30102 B09408.118;30244 B09408.92;29910 B09408.160;30102 B09408.93;30074 \
    B09408.119;30244 B09408.152;34396 B09408.132;34475 B09408.95;34475 B09408.156;34609 B09408.96;\
    35459 B09408.143;35509 B09408.105;35509 B09408.161;35592 B09408.106;36389 B09408.135;36468 B09\
    408.107;36475 B09408.126;36602 B09408.108;36389 B09408.162;36475 B09408.109;36468 B09408.127;3\
    6602 B09408.154;36683 B09408.136;36705 B09408.111;36705 B09408.158;36750 B09408.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09520
end
end

/- ENReplay.Batches.Degree.B0149 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09536


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08090 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-923179) 33554432, degreeTerms% "08090 1;08091 -\
    1;25322 -1;25495 -2;25592 -1;29910 -2;30074 -2;30102 -2;30244 -2;34396 -1;34475 -2;34609 -1;35\
    459 -1;35509 -2;35592 -1;36389 -2;36468 -2;36475 -2;36602 -2;36683 -1;36705 -2;36750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08091 B09408.141;25322 B09408.142;25495 B09408.89;25495 B09408.159;25592 B09408.90;29910 B0940\
    8.131;30074 B09408.91;30102 B09408.118;30244 B09408.92;29910 B09408.160;30102 B09408.93;30074 \
    B09408.119;30244 B09408.152;34396 B09408.132;34475 B09408.95;34475 B09408.156;34609 B09408.96;\
    35459 B09408.143;35509 B09408.105;35509 B09408.161;35592 B09408.106;36389 B09408.135;36468 B09\
    408.107;36475 B09408.126;36602 B09408.108;36389 B09408.162;36475 B09408.109;36468 B09408.127;3\
    6602 B09408.154;36683 B09408.136;36705 B09408.111;36705 B09408.158;36750 B09408.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1092847) 67108864, degreeTerms% "08094 1;08100 -\
    1;17397 -1;17628 -1;20556 -1;20762 -1;20564 -1;20769 -1;24022 -1;24103 -1;25493 -1;25591 -1;30\
    073 -1;30243 -1;30103 -1;30253 -1;34476 -1;34610 -1;25496 -1;25593 -1;30075 -1;30245 -1;30105 \
    -1;30254 -1;34477 -1;34611 -1;35510 -1;35593 -1;36469 -1;36603 -1;36477 -1;36610 -1;36706 -1;3\
    6751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08100 B09408.80;17397 B09408.81;17628 B09408.82;20556 B09408.83;20762 B09408.84;20564 B09408.8\
    5;20769 B09408.86;24022 B09408.87;24103 B09408.88;25493 B09408.89;25591 B09408.90;30073 B09408\
    .91;30243 B09408.92;30103 B09408.93;30253 B09408.94;34476 B09408.95;34610 B09408.96;25496 B094\
    08.97;25593 B09408.98;30075 B09408.99;30245 B09408.100;30105 B09408.101;30254 B09408.102;3447\
    7 B09408.103;34611 B09408.104;35510 B09408.105;35593 B09408.106;36469 B09408.107;36603 B09408.\
    108;36477 B09408.109;36610 B09408.110;36706 B09408.111;36751 B09408.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1843497) 67108864, degreeTerms% "08094 1;08099 -\
    1;17402 -1;17628 -1;20576 -1;20762 -1;20577 -1;20769 -1;24034 -1;24103 -1;25485 -1;25591 -1;30\
    093 -1;30243 -1;30095 -1;30253 -1;34484 -1;34610 -1;25508 -1;25593 -1;30110 -1;30245 -1;30112 \
    -1;30254 -1;34491 -1;34611 -1;35515 -1;35593 -1;36483 -1;36603 -1;36484 -1;36610 -1;36712 -1;3\
    6751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08099 B09408.80;17402 B09408.113;17628 B09408.82;20576 B09408.114;20762 B09408.84;20577 B09408\
    .115;20769 B09408.86;24034 B09408.116;24103 B09408.88;25485 B09408.117;25591 B09408.90;30093 B\
    09408.118;30243 B09408.92;30095 B09408.119;30253 B09408.94;34484 B09408.120;34610 B09408.96;25\
    508 B09408.121;25593 B09408.98;30110 B09408.122;30245 B09408.100;30112 B09408.123;30254 B09408\
    .102;34491 B09408.124;34611 B09408.104;35515 B09408.125;35593 B09408.106;36483 B09408.126;3660\
    3 B09408.108;36484 B09408.127;36610 B09408.110;36712 B09408.128;36751 B09408.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (228039) 16777216, degreeTerms% "08094 1;0809\
    8 -1;20367 -1;20556 -1;20576 -1;20762 -1;23918 -1;24022 -1;24034 -1;24103 -1;29909 -1;3007\
    3 -1;30093 -1;30243 -1;34397 -1;34476 -1;34484 -1;34610 -1;29911 -1;30075 -1;30110 -1;3024\
    5 -1;34398 -1;34477 -1;34491 -1;34611 -1;36390 -1;36469 -1;36483 -1;36603 -1;36684 -1;3670\
    6 -1;36712 -1;36751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08098 B09408.80;20367 B09408.129;20556 B09408.83;20576 B09408.114;20762 B09408.84;23918 B09408\
    .130;24022 B09408.87;24034 B09408.116;24103 B09408.88;29909 B09408.131;30073 B09408.91;30093 B\
    09408.118;30243 B09408.92;34397 B09408.132;34476 B09408.95;34484 B09408.120;34610 B09408.96;29\
    911 B09408.133;30075 B09408.99;30110 B09408.122;30245 B09408.100;34398 B09408.134;34477 B09408\
    .103;34491 B09408.124;34611 B09408.104;36390 B09408.135;36469 B09408.107;36483 B09408.126;3660\
    3 B09408.108;36684 B09408.136;36706 B09408.111;36712 B09408.128;36751 B09408.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1670205) 33554432, degreeTerms% "08094 1;08\
    097 -1;20373 -1;20564 -1;20577 -1;20769 -1;23918 -1;24022 -1;24034 -1;24103 -1;29919 -1;30\
    103 -1;30095 -1;30253 -1;34397 -1;34476 -1;34484 -1;34610 -1;29927 -1;30105 -1;30112 -1;30\
    254 -1;34398 -1;34477 -1;34491 -1;34611 -1;36397 -1;36477 -1;36484 -1;36610 -1;36684 -1;36\
    706 -1;36712 -1;36751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08097 B09408.80;20373 B09408.137;20564 B09408.85;20577 B09408.115;20769 B09408.86;23918 B09408\
    .130;24022 B09408.87;24034 B09408.116;24103 B09408.88;29919 B09408.160;30103 B09408.93;30095 B\
    09408.119;30253 B09408.94;34397 B09408.132;34476 B09408.95;34484 B09408.120;34610 B09408.96;29\
    927 B09408.139;30105 B09408.101;30112 B09408.123;30254 B09408.102;34398 B09408.134;34477 B0940\
    8.103;34491 B09408.124;34611 B09408.104;36397 B09408.140;36477 B09408.109;36484 B09408.127;366\
    10 B09408.110;36684 B09408.136;36706 B09408.111;36712 B09408.128;36751 B09408.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2255297) 67108864, degreeTerms% "08094 1;08\
    096 -1;25314 -1;25493 -1;25485 -1;25591 -1;29909 -1;30073 -1;30093 -1;30243 -1;29919 -1;30\
    103 -1;30095 -1;30253 -1;34397 -1;34476 -1;34484 -1;34610 -1;35460 -1;35510 -1;35515 -1;35\
    593 -1;36390 -1;36469 -1;36483 -1;36603 -1;36397 -1;36477 -1;36484 -1;36610 -1;36684 -1;36\
    706 -1;36712 -1;36751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08096 B09408.80;25314 B09408.163;25493 B09408.89;25485 B09408.117;25591 B09408.90;29909 B09408\
    .131;30073 B09408.91;30093 B09408.118;30243 B09408.92;29919 B09408.160;30103 B09408.93;30095 B\
    09408.119;30253 B09408.94;34397 B09408.132;34476 B09408.95;34484 B09408.120;34610 B09408.96;35\
    460 B09408.143;35510 B09408.105;35515 B09408.125;35593 B09408.106;36390 B09408.135;36469 B0940\
    8.107;36483 B09408.126;36603 B09408.108;36397 B09408.140;36477 B09408.109;36484 B09408.127;366\
    10 B09408.110;36684 B09408.136;36706 B09408.111;36712 B09408.128;36751 B09408.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-5465017) 67108864, degreeTerms% "08094 1;08\
    095 -1;25323 -1;25496 -1;25508 -1;25593 -1;29911 -1;30075 -1;30110 -1;30245 -1;29927 -1;30\
    105 -1;30112 -1;30254 -1;34398 -1;34477 -1;34491 -1;34611 -1;35460 -1;35510 -1;35515 -1;35\
    593 -1;36390 -1;36469 -1;36483 -1;36603 -1;36397 -1;36477 -1;36484 -1;36610 -1;36684 -1;36\
    706 -1;36712 -1;36751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08095 B09408.80;25323 B09408.148;25496 B09408.97;25508 B09408.121;25593 B09408.98;29911 B09408\
    .133;30075 B09408.99;30110 B09408.122;30245 B09408.100;29927 B09408.139;30105 B09408.101;3011\
    2 B09408.123;30254 B09408.102;34398 B09408.134;34477 B09408.103;34491 B09408.124;34611 B09408.\
    104;35460 B09408.143;35510 B09408.105;35515 B09408.125;35593 B09408.106;36390 B09408.135;3646\
    9 B09408.107;36483 B09408.126;36603 B09408.108;36397 B09408.140;36477 B09408.109;36484 B09408.\
    127;36610 B09408.110;36684 B09408.136;36706 B09408.111;36712 B09408.128;36751 B09408.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08101 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (141973) 16777216, degreeTerms% "08101 1;0810\
    6 -1;17398 -1;17629 -1;20557 -1;20763 -1;20565 -1;20770 -1;24023 -1;24104 -1;25498 -2;2559\
    4 -2;30077 -2;30247 -2;30107 -2;30257 -2;34481 -2;34615 -2;35512 -1;35595 -1;36472 -1;3660\
    6 -1;36480 -1;36613 -1;36707 -1;36752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08106 B09408.80;17398 B09408.81;17629 B09408.82;20557 B09408.83;20763 B09408.84;20565 B09408.8\
    5;20770 B09408.86;24023 B09408.87;24104 B09408.88;25498 B09408.89;25594 B09408.90;30077 B09408\
    .91;30247 B09408.92;30107 B09408.93;30257 B09408.94;34481 B09408.95;34615 B09408.96;25498 B094\
    08.97;25594 B09408.98;30077 B09408.99;30247 B09408.100;30107 B09408.101;30257 B09408.102;3448\
    1 B09408.103;34615 B09408.104;35512 B09408.105;35595 B09408.106;36472 B09408.107;36606 B09408.\
    108;36480 B09408.109;36613 B09408.110;36707 B09408.111;36752 B09408.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08101 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-714539) 67108864, degreeTerms% "08101 1;08105 -\
    1;17413 -1;17629 -1;20585 -1;20763 -1;20589 -1;20770 -1;24042 -1;24104 -1;25521 -2;25594 -2;30\
    122 -2;30247 -2;30133 -2;30257 -2;34504 -2;34615 -2;35525 -1;35595 -1;36496 -1;36606 -1;36501 \
    -1;36613 -1;36719 -1;36752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08105 B09408.80;17413 B09408.113;17629 B09408.82;20585 B09408.114;20763 B09408.84;20589 B09408\
    .115;20770 B09408.86;24042 B09408.116;24104 B09408.88;25521 B09408.117;25594 B09408.90;30122 B\
    09408.118;30247 B09408.92;30133 B09408.119;30257 B09408.94;34504 B09408.120;34615 B09408.96;25\
    521 B09408.121;25594 B09408.98;30122 B09408.122;30247 B09408.100;30133 B09408.123;30257 B09408\
    .102;34504 B09408.124;34615 B09408.104;35525 B09408.125;35595 B09408.106;36496 B09408.126;3660\
    6 B09408.108;36501 B09408.127;36613 B09408.110;36719 B09408.128;36752 B09408.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08101 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (148229) 16777216, degreeTerms% "08101 1;0810\
    4 -1;20368 -1;20557 -1;20585 -1;20763 -1;23919 -1;24023 -1;24042 -1;24104 -1;29913 -2;3007\
    7 -2;30122 -2;30247 -2;34402 -2;34481 -2;34504 -2;34615 -2;36393 -1;36472 -1;36496 -1;3660\
    6 -1;36685 -1;36707 -1;36719 -1;36752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08104 B09408.80;20368 B09408.129;20557 B09408.83;20585 B09408.114;20763 B09408.84;23919 B09408\
    .130;24023 B09408.87;24042 B09408.116;24104 B09408.88;29913 B09408.131;30077 B09408.91;30122 B\
    09408.118;30247 B09408.92;34402 B09408.132;34481 B09408.95;34504 B09408.120;34615 B09408.96;29\
    913 B09408.133;30077 B09408.99;30122 B09408.122;30247 B09408.100;34402 B09408.134;34481 B09408\
    .103;34504 B09408.124;34615 B09408.104;36393 B09408.135;36472 B09408.107;36496 B09408.126;3660\
    6 B09408.108;36685 B09408.136;36707 B09408.111;36719 B09408.128;36752 B09408.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08101 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-820725) 67108864, degreeTerms% "08101 1;08103 \
    -1;20374 -1;20565 -1;20589 -1;20770 -1;23919 -1;24023 -1;24042 -1;24104 -1;29929 -2;30107 -2;3\
    0133 -2;30257 -2;34402 -2;34481 -2;34504 -2;34615 -2;36400 -1;36480 -1;36501 -1;36613 -1;3668\
    5 -1;36707 -1;36719 -1;36752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08103 B09408.80;20374 B09408.137;20565 B09408.85;20589 B09408.115;20770 B09408.86;23919 B09408\
    .130;24023 B09408.87;24042 B09408.116;24104 B09408.88;29929 B09408.138;30107 B09408.93;30133 B\
    09408.119;30257 B09408.94;34402 B09408.132;34481 B09408.95;34504 B09408.120;34615 B09408.96;29\
    929 B09408.139;30107 B09408.101;30133 B09408.123;30257 B09408.102;34402 B09408.134;34481 B0940\
    8.103;34504 B09408.124;34615 B09408.104;36400 B09408.140;36480 B09408.109;36501 B09408.127;366\
    13 B09408.110;36685 B09408.136;36707 B09408.111;36719 B09408.128;36752 B09408.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08101 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-259959) 33554432, degreeTerms% "08101 1;08\
    102 -1;25325 -1;25498 -1;25521 -1;25594 -1;29913 -1;30077 -1;30122 -1;30247 -1;29929 -1;30\
    107 -1;30133 -1;30257 -1;34402 -1;34481 -1;34504 -1;34615 -1;35462 -1;35512 -1;35525 -1;35\
    595 -1;36393 -1;36472 -1;36496 -1;36606 -1;36400 -1;36480 -1;36501 -1;36613 -1;36685 -1;36\
    707 -1;36719 -1;36752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08102 B09408.141;25325 B09408.142;25498 B09408.89;25521 B09408.117;25594 B09408.90;29913 B0940\
    8.131;30077 B09408.91;30122 B09408.118;30247 B09408.92;29929 B09408.138;30107 B09408.93;30133 \
    B09408.119;30257 B09408.94;34402 B09408.132;34481 B09408.95;34504 B09408.120;34615 B09408.96;3\
    5462 B09408.143;35512 B09408.105;35525 B09408.125;35595 B09408.106;36393 B09408.135;36472 B094\
    08.107;36496 B09408.126;36606 B09408.108;36400 B09408.140;36480 B09408.109;36501 B09408.127;36\
    613 B09408.110;36685 B09408.136;36707 B09408.111;36719 B09408.128;36752 B09408.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-259959) 33554432, degreeTerms% "08101 1;08\
    102 -1;25325 -1;25498 -1;25521 -1;25594 -1;29913 -1;30077 -1;30122 -1;30247 -1;29929 -1;30\
    107 -1;30133 -1;30257 -1;34402 -1;34481 -1;34504 -1;34615 -1;35462 -1;35512 -1;35525 -1;35\
    595 -1;36393 -1;36472 -1;36496 -1;36606 -1;36400 -1;36480 -1;36501 -1;36613 -1;36685 -1;36\
    707 -1;36719 -1;36752 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (752237) 67108864, degreeTerms% "08107 1;08112 -\
    1;17399 -1;17630 -1;20574 -2;20772 -2;24032 -1;24106 -1;25480 -1;25586 -1;30090 -2;30249 -2;34\
    482 -1;34616 -1;25506 -1;25596 -1;30109 -2;30258 -2;34490 -1;34623 -1;35513 -1;35596 -1;36481 \
    -2;36614 -2;36708 -1;36753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08112 B09408.80;17399 B09408.81;17630 B09408.82;20574 B09408.83;20772 B09408.84;20574 B09408.8\
    5;20772 B09408.86;24032 B09408.87;24106 B09408.88;25480 B09408.89;25586 B09408.147;30090 B0940\
    8.91;30249 B09408.92;30090 B09408.93;30249 B09408.144;34482 B09408.95;34616 B09408.96;25506 B0\
    9408.97;25596 B09408.164;30109 B09408.99;30258 B09408.100;30109 B09408.101;30258 B09408.145;34\
    490 B09408.103;34623 B09408.104;35513 B09408.105;35596 B09408.106;36481 B09408.107;36614 B0940\
    8.108;36481 B09408.109;36614 B09408.110;36708 B09408.111;36753 B09408.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3922349) 67108864, degreeTerms% "08107 1;0\
    8111 -1;17414 -1;17630 -1;20591 -2;20772 -2;24045 -1;24106 -1;25512 -1;25586 -1;30124 -2;3\
    0249 -2;34505 -1;34616 -1;25522 -1;25596 -1;30135 -2;30258 -2;34510 -1;34623 -1;35526 -1;3\
    5596 -1;36502 -2;36614 -2;36720 -1;36753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08111 B09408.80;17414 B09408.113;17630 B09408.82;20591 B09408.114;20772 B09408.84;20591 B09408\
    .115;20772 B09408.86;24045 B09408.116;24106 B09408.88;25512 B09408.117;25586 B09408.147;30124 \
    B09408.118;30249 B09408.92;30124 B09408.119;30249 B09408.144;34505 B09408.120;34616 B09408.96;\
    25522 B09408.121;25596 B09408.164;30135 B09408.122;30258 B09408.100;30135 B09408.123;30258 B09\
    408.145;34510 B09408.124;34623 B09408.104;35526 B09408.125;35596 B09408.106;36502 B09408.126;3\
    6614 B09408.108;36502 B09408.127;36614 B09408.110;36720 B09408.128;36753 B09408.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (497305) 67108864, degreeTerms% "08107 1;08110 -\
    1;20376 -1;20574 -1;20591 -1;20772 -1;23922 -1;24032 -1;24045 -1;24106 -1;29915 -1;30090 -1;30\
    124 -1;30249 -1;34403 -1;34482 -1;34505 -1;34616 -1;29931 -1;30109 -1;30135 -1;30258 -1;34410 \
    -1;34490 -1;34510 -1;34623 -1;36401 -1;36481 -1;36502 -1;36614 -1;36686 -1;36708 -1;36720 -1;3\
    6753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08110 B09408.146;20376 B09408.129;20574 B09408.83;20591 B09408.114;20772 B09408.84;23922 B0940\
    8.130;24032 B09408.87;24045 B09408.116;24106 B09408.88;29915 B09408.131;30090 B09408.91;30124 \
    B09408.118;30249 B09408.92;34403 B09408.132;34482 B09408.95;34505 B09408.120;34616 B09408.96;2\
    9931 B09408.133;30109 B09408.99;30135 B09408.122;30258 B09408.100;34410 B09408.134;34490 B0940\
    8.103;34510 B09408.124;34623 B09408.104;36401 B09408.135;36481 B09408.107;36502 B09408.126;366\
    14 B09408.108;36686 B09408.136;36708 B09408.111;36720 B09408.128;36753 B09408.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09552


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (497305) 67108864, degreeTerms% "08107 1;0811\
    0 -1;20376 -1;20574 -1;20591 -1;20772 -1;23922 -1;24032 -1;24045 -1;24106 -1;29915 -1;3009\
    0 -1;30124 -1;30249 -1;34403 -1;34482 -1;34505 -1;34616 -1;29931 -1;30109 -1;30135 -1;3025\
    8 -1;34410 -1;34490 -1;34510 -1;34623 -1;36401 -1;36481 -1;36502 -1;36614 -1;36686 -1;3670\
    8 -1;36720 -1;36753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08110 B09408.146;20376 B09408.129;20574 B09408.83;20591 B09408.114;20772 B09408.84;23922 B0940\
    8.130;24032 B09408.87;24045 B09408.116;24106 B09408.88;29915 B09408.131;30090 B09408.91;30124 \
    B09408.118;30249 B09408.92;34403 B09408.132;34482 B09408.95;34505 B09408.120;34616 B09408.96;2\
    9931 B09408.133;30109 B09408.99;30135 B09408.122;30258 B09408.100;34410 B09408.134;34490 B0940\
    8.103;34510 B09408.124;34623 B09408.104;36401 B09408.135;36481 B09408.107;36502 B09408.126;366\
    14 B09408.108;36686 B09408.136;36708 B09408.111;36720 B09408.128;36753 B09408.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1987383) 67108864, degreeTerms% "08107 1;08109 \
    -1;25310 -1;25480 -1;25512 -1;25586 -1;29915 -2;30090 -2;30124 -2;30249 -2;34403 -1;34482 -1;3\
    4505 -1;34616 -1;35463 -1;35513 -1;35526 -1;35596 -1;36401 -2;36481 -2;36502 -2;36614 -2;3668\
    6 -1;36708 -1;36720 -1;36753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08109 B09408.80;25310 B09408.142;25480 B09408.89;25512 B09408.117;25586 B09408.147;29915 B0940\
    8.131;30090 B09408.91;30124 B09408.118;30249 B09408.92;29915 B09408.138;30090 B09408.93;30124 \
    B09408.119;30249 B09408.144;34403 B09408.132;34482 B09408.95;34505 B09408.120;34616 B09408.96;\
    35463 B09408.143;35513 B09408.105;35526 B09408.125;35596 B09408.106;36401 B09408.135;36481 B09\
    408.107;36502 B09408.126;36614 B09408.108;36401 B09408.140;36481 B09408.109;36502 B09408.127;3\
    6614 B09408.110;36686 B09408.136;36708 B09408.111;36720 B09408.128;36753 B09408.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1116051) 33554432, degreeTerms% "08107 1;08108 \
    -1;25326 -1;25506 -1;25522 -1;25596 -1;29931 -2;30109 -2;30135 -2;30258 -2;34410 -1;34490 -1;3\
    4510 -1;34623 -1;35463 -1;35513 -1;35526 -1;35596 -1;36401 -2;36481 -2;36502 -2;36614 -2;3668\
    6 -1;36708 -1;36720 -1;36753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08108 B09408.80;25326 B09408.148;25506 B09408.97;25522 B09408.121;25596 B09408.164;29931 B0940\
    8.133;30109 B09408.99;30135 B09408.122;30258 B09408.100;29931 B09408.139;30109 B09408.101;3013\
    5 B09408.123;30258 B09408.145;34410 B09408.134;34490 B09408.103;34510 B09408.124;34623 B09408.\
    104;35463 B09408.143;35513 B09408.105;35526 B09408.125;35596 B09408.106;36401 B09408.135;3648\
    1 B09408.107;36502 B09408.126;36614 B09408.108;36401 B09408.140;36481 B09408.109;36502 B09408.\
    127;36614 B09408.110;36686 B09408.136;36708 B09408.111;36720 B09408.128;36753 B09408.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08113 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (759051) 33554432, degreeTerms% "08113 1;0811\
    7 -1;17400 -1;17631 -1;20575 -2;20773 -2;24033 -1;24107 -1;25483 -2;25589 -2;30092 -4;3025\
    1 -4;34483 -2;34617 -2;35514 -1;35597 -1;36482 -2;36615 -2;36709 -1;36754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08117 B09408.80;17400 B09408.81;17631 B09408.82;20575 B09408.83;20773 B09408.84;20575 B09408.8\
    5;20773 B09408.86;24033 B09408.87;24107 B09408.88;25483 B09408.89;25589 B09408.147;30092 B0940\
    8.91;30251 B09408.92;30092 B09408.93;30251 B09408.144;34483 B09408.95;34617 B09408.96;25483 B0\
    9408.97;25589 B09408.164;30092 B09408.99;30251 B09408.100;30092 B09408.101;30251 B09408.145;34\
    483 B09408.103;34617 B09408.104;35514 B09408.105;35597 B09408.106;36482 B09408.107;36615 B0940\
    8.108;36482 B09408.109;36615 B09408.110;36709 B09408.111;36754 B09408.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08113 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (783235) 67108864, degreeTerms% "08113 1;0811\
    6 -1;17415 -1;17631 -1;20592 -2;20773 -2;24046 -1;24107 -1;25514 -2;25589 -2;30126 -4;3025\
    1 -4;34506 -2;34617 -2;35527 -1;35597 -1;36503 -2;36615 -2;36721 -1;36754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08116 B09408.80;17415 B09408.113;17631 B09408.82;20592 B09408.114;20773 B09408.84;20592 B09408\
    .115;20773 B09408.86;24046 B09408.116;24107 B09408.88;25514 B09408.117;25589 B09408.147;30126 \
    B09408.118;30251 B09408.92;30126 B09408.119;30251 B09408.144;34506 B09408.120;34617 B09408.96;\
    25514 B09408.121;25589 B09408.164;30126 B09408.122;30251 B09408.100;30126 B09408.123;30251 B09\
    408.145;34506 B09408.124;34617 B09408.104;35527 B09408.125;35597 B09408.106;36503 B09408.126;3\
    6615 B09408.108;36503 B09408.127;36615 B09408.110;36721 B09408.128;36754 B09408.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08113 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-273481) 67108864, degreeTerms% "08113 1;08115 -\
    1;20377 -1;20575 -1;20592 -1;20773 -1;23923 -1;24033 -1;24046 -1;24107 -1;29917 -2;30092 -2;30\
    126 -2;30251 -2;34404 -2;34483 -2;34506 -2;34617 -2;36402 -1;36482 -1;36503 -1;36615 -1;36687 \
    -1;36709 -1;36721 -1;36754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08115 B09408.146;20377 B09408.129;20575 B09408.83;20592 B09408.114;20773 B09408.84;23923 B0940\
    8.130;24033 B09408.87;24046 B09408.116;24107 B09408.88;29917 B09408.131;30092 B09408.91;30126 \
    B09408.118;30251 B09408.92;34404 B09408.132;34483 B09408.95;34506 B09408.120;34617 B09408.96;2\
    9917 B09408.133;30092 B09408.99;30126 B09408.122;30251 B09408.100;34404 B09408.134;34483 B0940\
    8.103;34506 B09408.124;34617 B09408.104;36402 B09408.135;36482 B09408.107;36503 B09408.126;366\
    15 B09408.108;36687 B09408.136;36709 B09408.111;36721 B09408.128;36754 B09408.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-273481) 67108864, degreeTerms% "08113 1;08115 -\
    1;20377 -1;20575 -1;20592 -1;20773 -1;23923 -1;24033 -1;24046 -1;24107 -1;29917 -2;30092 -2;30\
    126 -2;30251 -2;34404 -2;34483 -2;34506 -2;34617 -2;36402 -1;36482 -1;36503 -1;36615 -1;36687 \
    -1;36709 -1;36721 -1;36754 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08113 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1960877) 67108864, degreeTerms% "08113 1;08114 \
    -1;25312 -1;25483 -1;25514 -1;25589 -1;29917 -2;30092 -2;30126 -2;30251 -2;34404 -1;34483 -1;3\
    4506 -1;34617 -1;35464 -1;35514 -1;35527 -1;35597 -1;36402 -2;36482 -2;36503 -2;36615 -2;3668\
    7 -1;36709 -1;36721 -1;36754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08114 B09408.141;25312 B09408.142;25483 B09408.89;25514 B09408.117;25589 B09408.147;2991\
      7 B09408.131;30092 B09408.91;30126 B09408.118;30251 B09408.92;29917 B09408.138;30092 B09\
      408.93;30126 B09408.119;30251 B09408.144;34404 B09408.132;34483 B09408.95;34506 B09408.1\
      20;34617 B09408.96;35464 B09408.143;35514 B09408.105;35527 B09408.125;35597 B09408.106;3\
      6402 B09408.135;36482 B09408.107;36503 B09408.126;36615 B09408.108;36402 B09408.140;3648\
      2 B09408.109;36503 B09408.127;36615 B09408.110;36687 B09408.136;36709 B09408.111;36721 B\
      09408.128;36754 B09408.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1960877) 67108864, degreeTerms% "08113 1;08114 \
    -1;25312 -1;25483 -1;25514 -1;25589 -1;29917 -2;30092 -2;30126 -2;30251 -2;34404 -1;34483 -1;3\
    4506 -1;34617 -1;35464 -1;35514 -1;35527 -1;35597 -1;36402 -2;36482 -2;36503 -2;36615 -2;3668\
    7 -1;36709 -1;36721 -1;36754 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08118 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-793553) 67108864, degreeTerms% "08118 1;08122 -\
    1;17403 -1;17632 -1;20578 -2;20774 -2;24035 -1;24108 -1;25484 -1;25590 -1;30094 -2;30252 -2;34\
    485 -1;34618 -1;25509 -1;25597 -1;30113 -2;30259 -2;34493 -1;34624 -1;35516 -1;35598 -1;36485 \
    -2;36616 -2;36713 -1;36755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08122 B09408.149;17403 B09408.81;17632 B09408.82;20578 B09408.83;20774 B09408.84;20578 B09408.\
    85;20774 B09408.86;24035 B09408.87;24108 B09408.88;25484 B09408.89;25590 B09408.147;30094 B094\
    08.91;30252 B09408.92;30094 B09408.93;30252 B09408.144;34485 B09408.95;34618 B09408.96;25509 B\
    09408.97;25597 B09408.164;30113 B09408.99;30259 B09408.100;30113 B09408.101;30259 B09408.145;3\
    4493 B09408.103;34624 B09408.104;35516 B09408.105;35598 B09408.106;36485 B09408.107;36616 B094\
    08.108;36485 B09408.109;36616 B09408.110;36713 B09408.111;36755 B09408.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-793553) 67108864, degreeTerms% "08118 1;08122 \
    -1;17403 -1;17632 -1;20578 -2;20774 -2;24035 -1;24108 -1;25484 -1;25590 -1;30094 -2;30252 -2;3\
    4485 -1;34618 -1;25509 -1;25597 -1;30113 -2;30259 -2;34493 -1;34624 -1;35516 -1;35598 -1;3648\
    5 -2;36616 -2;36713 -1;36755 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08118 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1062213) 67108864, degreeTerms% "08118 1;0\
    8121 -1;20378 -1;20578 -2;20774 -1;23924 -1;24035 -2;24108 -1;29918 -1;30094 -2;30252 -1;3\
    4405 -1;34485 -2;34618 -1;29932 -1;30113 -2;30259 -1;34411 -1;34493 -2;34624 -1;36403 -1;3\
    6485 -2;36616 -1;36688 -1;36713 -2;36755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08121 B09408.146;20378 B09408.129;20578 B09408.83;20578 B09408.114;20774 B09408.84;23924 B0940\
    8.130;24035 B09408.87;24035 B09408.116;24108 B09408.88;29918 B09408.131;30094 B09408.91;30094 \
    B09408.118;30252 B09408.92;34405 B09408.132;34485 B09408.95;34485 B09408.120;34618 B09408.96;2\
    9932 B09408.133;30113 B09408.99;30113 B09408.122;30259 B09408.100;34411 B09408.134;34493 B0940\
    8.103;34493 B09408.124;34624 B09408.104;36403 B09408.135;36485 B09408.107;36485 B09408.126;366\
    16 B09408.108;36688 B09408.136;36713 B09408.111;36713 B09408.128;36755 B09408.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1062213) 67108864, degreeTerms% "08118 1;0\
    8121 -1;20378 -1;20578 -2;20774 -1;23924 -1;24035 -2;24108 -1;29918 -1;30094 -2;30252 -1;3\
    4405 -1;34485 -2;34618 -1;29932 -1;30113 -2;30259 -1;34411 -1;34493 -2;34624 -1;36403 -1;3\
    6485 -2;36616 -1;36688 -1;36713 -2;36755 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08118 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (84223) 4194304, degreeTerms% "08118 1;08120 -1;\
    25313 -1;25484 -2;25590 -1;29918 -2;30094 -4;30252 -2;34405 -1;34485 -2;34618 -1;35465 -1;3551\
    6 -2;35598 -1;36403 -2;36485 -4;36616 -2;36688 -1;36713 -2;36755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08120 B09408.80;25313 B09408.142;25484 B09408.89;25484 B09408.117;25590 B09408.147;29918 B0940\
    8.131;30094 B09408.91;30094 B09408.118;30252 B09408.92;29918 B09408.138;30094 B09408.93;30094 \
    B09408.119;30252 B09408.144;34405 B09408.132;34485 B09408.95;34485 B09408.120;34618 B09408.96;\
    35465 B09408.143;35516 B09408.105;35516 B09408.125;35598 B09408.106;36403 B09408.135;36485 B09\
    408.107;36485 B09408.126;36616 B09408.108;36403 B09408.140;36485 B09408.109;36485 B09408.127;3\
    6616 B09408.110;36688 B09408.136;36713 B09408.111;36713 B09408.128;36755 B09408.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08118 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-979329) 33554432, degreeTerms% "08118 1;08119 \
    -1;25327 -1;25509 -2;25597 -1;29932 -2;30113 -4;30259 -2;34411 -1;34493 -2;34624 -1;35465 -1;3\
    5516 -2;35598 -1;36403 -2;36485 -4;36616 -2;36688 -1;36713 -2;36755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08119 B09408.80;25327 B09408.148;25509 B09408.97;25509 B09408.121;25597 B09408.164;29932 B0940\
    8.133;30113 B09408.99;30113 B09408.122;30259 B09408.100;29932 B09408.139;30113 B09408.101;3011\
    3 B09408.123;30259 B09408.145;34411 B09408.134;34493 B09408.103;34493 B09408.124;34624 B09408.\
    104;35465 B09408.143;35516 B09408.105;35516 B09408.125;35598 B09408.106;36403 B09408.135;3648\
    5 B09408.107;36485 B09408.126;36616 B09408.108;36403 B09408.140;36485 B09408.109;36485 B09408.\
    127;36616 B09408.110;36688 B09408.136;36713 B09408.111;36713 B09408.128;36755 B09408.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08123 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (788371) 16777216, degreeTerms% "08123 1;08126 -\
    1;17404 -1;17633 -1;20579 -2;20775 -2;24036 -1;24109 -1;25486 -1;25593 -2;30096 -2;30254 -4;34\
    486 -1;34619 -2;25507 -1;30111 -2;34492 -1;35517 -1;35599 -1;36486 -2;36617 -2;36714 -1;36756 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08126 B09408.165;17404 B09408.81;17633 B09408.82;20579 B09408.83;20775 B09408.84;20579 B09408.\
    85;20775 B09408.86;24036 B09408.87;24109 B09408.88;25486 B09408.89;25593 B09408.147;30096 B094\
    08.91;30254 B09408.92;30096 B09408.93;30254 B09408.144;34486 B09408.95;34619 B09408.96;25507 B\
    09408.97;25593 B09408.166;30111 B09408.99;30254 B09408.167;30111 B09408.101;30254 B09408.153;3\
    4492 B09408.103;34619 B09408.168;35517 B09408.105;35599 B09408.106;36486 B09408.107;36617 B094\
    08.108;36486 B09408.109;36617 B09408.110;36714 B09408.111;36756 B09408.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09568


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08123 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (788371) 16777216, degreeTerms% "08123 1;0812\
    6 -1;17404 -1;17633 -1;20579 -2;20775 -2;24036 -1;24109 -1;25507 -1;25593 -2;30111 -2;3025\
    4 -4;34492 -1;34619 -2;25486 -1;30096 -2;34486 -1;35517 -1;35599 -1;36486 -2;36617 -2;3671\
    4 -1;36756 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08126 B09408.165;17404 B09408.81;17633 B09408.82;20579 B09408.83;20775 B09408.84;20579 B09408.\
    85;20775 B09408.86;24036 B09408.87;24109 B09408.88;25486 B09408.89;25593 B09408.147;30096 B094\
    08.91;30254 B09408.92;30096 B09408.93;30254 B09408.144;34486 B09408.95;34619 B09408.96;25507 B\
    09408.97;25593 B09408.166;30111 B09408.99;30254 B09408.167;30111 B09408.101;30254 B09408.153;3\
    4492 B09408.103;34619 B09408.168;35517 B09408.105;35599 B09408.106;36486 B09408.107;36617 B094\
    08.108;36486 B09408.109;36617 B09408.110;36714 B09408.111;36756 B09408.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08123 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1845629) 67108864, degreeTerms% "08123 1;08125 \
    -1;20379 -1;20579 -2;20775 -1;23925 -1;24036 -2;24109 -1;29920 -2;30096 -2;30111 -2;30254 -2;3\
    4406 -2;34486 -2;34492 -2;34619 -2;36404 -1;36486 -2;36617 -1;36689 -1;36714 -2;36756 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08125 B09408.146;20379 B09408.129;20579 B09408.83;20579 B09408.169;20775 B09408.84;23925 B0940\
    8.130;24036 B09408.87;24036 B09408.170;24109 B09408.88;29920 B09408.131;30096 B09408.91;30111 \
    B09408.118;30254 B09408.92;34406 B09408.132;34486 B09408.95;34492 B09408.120;34619 B09408.96;2\
    9920 B09408.171;30111 B09408.99;30096 B09408.122;30254 B09408.167;34406 B09408.172;34492 B0940\
    8.103;34486 B09408.124;34619 B09408.168;36404 B09408.135;36486 B09408.107;36486 B09408.173;366\
    17 B09408.108;36689 B09408.136;36714 B09408.111;36714 B09408.174;36756 B09408.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1845629) 67108864, degreeTerms% "08123 1;08125 \
    -1;20379 -1;20579 -2;20775 -1;23925 -1;24036 -2;24109 -1;29920 -2;30096 -2;30111 -2;30254 -2;3\
    4406 -2;34486 -2;34492 -2;34619 -2;36404 -1;36486 -2;36617 -1;36689 -1;36714 -2;36756 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08123 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1830701) 67108864, degreeTerms% "08123 1;08124 \
    -1;25315 -1;25486 -1;25507 -1;25593 -1;29920 -2;30096 -2;30111 -2;30254 -2;34406 -1;34486 -1;3\
    4492 -1;34619 -1;35466 -1;35517 -2;35599 -1;36404 -2;36486 -4;36617 -2;36689 -1;36714 -2;3675\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08124 B09408.165;25315 B09408.142;25486 B09408.89;25507 B09408.117;25593 B09408.147;2992\
      0 B09408.131;30096 B09408.91;30111 B09408.118;30254 B09408.92;29920 B09408.138;30096 B09\
      408.93;30111 B09408.119;30254 B09408.144;34406 B09408.132;34486 B09408.95;34492 B09408.1\
      20;34619 B09408.96;35466 B09408.143;35517 B09408.105;35517 B09408.175;35599 B09408.106;3\
      6404 B09408.135;36486 B09408.107;36486 B09408.173;36617 B09408.108;36404 B09408.140;3648\
      6 B09408.109;36486 B09408.176;36617 B09408.110;36689 B09408.136;36714 B09408.111;36714 B\
      09408.174;36756 B09408.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08123 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1830701) 67108864, degreeTerms% "08123 1;08124 \
    -1;25315 -1;25507 -1;25486 -1;25593 -1;29920 -2;30111 -2;30096 -2;30254 -2;34406 -1;34492 -1;3\
    4486 -1;34619 -1;35466 -1;35517 -2;35599 -1;36404 -2;36486 -4;36617 -2;36689 -1;36714 -2;3675\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08124 B09408.165;25315 B09408.142;25486 B09408.89;25507 B09408.117;25593 B09408.147;2992\
      0 B09408.131;30096 B09408.91;30111 B09408.118;30254 B09408.92;29920 B09408.138;30096 B09\
      408.93;30111 B09408.119;30254 B09408.144;34406 B09408.132;34486 B09408.95;34492 B09408.1\
      20;34619 B09408.96;35466 B09408.143;35517 B09408.105;35517 B09408.175;35599 B09408.106;3\
      6404 B09408.135;36486 B09408.107;36486 B09408.173;36617 B09408.108;36404 B09408.140;3648\
      6 B09408.109;36486 B09408.176;36617 B09408.110;36689 B09408.136;36714 B09408.111;36714 B\
      09408.174;36756 B09408.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08127 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-377345) 67108864, degreeTerms% "08127 1;08132 -\
    1;17405 -1;17634 -1;20580 -2;20776 -2;24037 -1;24110 -1;25488 -1;25595 -1;30098 -2;30256 -2;34\
    489 -1;34622 -1;25511 -1;25598 -1;30115 -2;30261 -2;34496 -1;34627 -1;35520 -1;35602 -1;36490 \
    -2;36621 -2;36715 -1;36757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08132 B09408.80;17405 B09408.81;17634 B09408.82;20580 B09408.83;20776 B09408.84;20580 B09408.8\
    5;20776 B09408.86;24037 B09408.87;24110 B09408.88;25488 B09408.89;25595 B09408.147;30098 B0940\
    8.91;30256 B09408.92;30098 B09408.93;30256 B09408.144;34489 B09408.95;34622 B09408.96;25511 B0\
    9408.97;25598 B09408.98;30115 B09408.99;30261 B09408.100;30115 B09408.101;30261 B09408.145;344\
    96 B09408.103;34627 B09408.104;35520 B09408.105;35602 B09408.106;36490 B09408.107;36621 B09408\
    .108;36490 B09408.109;36621 B09408.110;36715 B09408.111;36757 B09408.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08127 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-139343) 8388608, degreeTerms% "08127 1;0813\
    1 -1;17416 -1;17634 -1;20593 -2;20776 -2;24047 -1;24110 -1;25516 -1;25595 -1;30128 -2;3025\
    6 -2;34509 -1;34622 -1;25524 -1;25598 -1;30137 -2;30261 -2;34513 -1;34627 -1;35530 -1;3560\
    2 -1;36507 -2;36621 -2;36722 -1;36757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08131 B09408.80;17416 B09408.113;17634 B09408.82;20593 B09408.114;20776 B09408.84;20593 B09408\
    .115;20776 B09408.86;24047 B09408.116;24110 B09408.88;25516 B09408.117;25595 B09408.147;30128 \
    B09408.118;30256 B09408.92;30128 B09408.119;30256 B09408.144;34509 B09408.120;34622 B09408.96;\
    25524 B09408.121;25598 B09408.98;30137 B09408.122;30261 B09408.100;30137 B09408.123;30261 B094\
    08.145;34513 B09408.124;34627 B09408.104;35530 B09408.125;35602 B09408.106;36507 B09408.126;36\
    621 B09408.108;36507 B09408.127;36621 B09408.110;36722 B09408.128;36757 B09408.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08127 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (749331) 67108864, degreeTerms% "08127 1;0813\
    0 -1;20380 -1;20580 -1;20593 -1;20776 -1;23926 -1;24037 -1;24047 -1;24110 -1;29922 -1;3009\
    8 -1;30128 -1;30256 -1;34409 -1;34489 -1;34509 -1;34622 -1;29934 -1;30115 -1;30137 -1;3026\
    1 -1;34414 -1;34496 -1;34513 -1;34627 -1;36408 -1;36490 -1;36507 -1;36621 -1;36690 -1;3671\
    5 -1;36722 -1;36757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08130 B09408.146;20380 B09408.129;20580 B09408.83;20593 B09408.114;20776 B09408.84;23926 B0940\
    8.130;24037 B09408.87;24047 B09408.116;24110 B09408.88;29922 B09408.131;30098 B09408.91;30128 \
    B09408.118;30256 B09408.92;34409 B09408.132;34489 B09408.95;34509 B09408.120;34622 B09408.96;2\
    9934 B09408.133;30115 B09408.99;30137 B09408.122;30261 B09408.100;34414 B09408.134;34496 B0940\
    8.103;34513 B09408.124;34627 B09408.104;36408 B09408.135;36490 B09408.107;36507 B09408.126;366\
    21 B09408.108;36690 B09408.136;36715 B09408.111;36722 B09408.128;36757 B09408.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (749331) 67108864, degreeTerms% "08127 1;0813\
    0 -1;20380 -1;20580 -1;20593 -1;20776 -1;23926 -1;24037 -1;24047 -1;24110 -1;29922 -1;3009\
    8 -1;30128 -1;30256 -1;34409 -1;34489 -1;34509 -1;34622 -1;29934 -1;30115 -1;30137 -1;3026\
    1 -1;34414 -1;34496 -1;34513 -1;34627 -1;36408 -1;36490 -1;36507 -1;36621 -1;36690 -1;3671\
    5 -1;36722 -1;36757 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08127 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (70441) 4194304, degreeTerms% "08127 1;08129 \
    -1;25317 -1;25488 -1;25516 -1;25595 -1;29922 -2;30098 -2;30128 -2;30256 -2;34409 -1;34489 \
    -1;34509 -1;34622 -1;35469 -1;35520 -1;35530 -1;35602 -1;36408 -2;36490 -2;36507 -2;36621 \
    -2;36690 -1;36715 -1;36722 -1;36757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08129 B09408.80;25317 B09408.142;25488 B09408.89;25516 B09408.117;25595 B09408.147;29922 B0940\
    8.131;30098 B09408.91;30128 B09408.118;30256 B09408.92;29922 B09408.138;30098 B09408.93;30128 \
    B09408.119;30256 B09408.144;34409 B09408.132;34489 B09408.95;34509 B09408.120;34622 B09408.96;\
    35469 B09408.143;35520 B09408.105;35530 B09408.125;35602 B09408.106;36408 B09408.135;36490 B09\
    408.107;36507 B09408.126;36621 B09408.108;36408 B09408.140;36490 B09408.109;36507 B09408.127;3\
    6621 B09408.110;36690 B09408.136;36715 B09408.111;36722 B09408.128;36757 B09408.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08127 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (535071) 67108864, degreeTerms% "08127 1;08128 -\
    1;25329 -1;25511 -1;25524 -1;25598 -1;29934 -2;30115 -2;30137 -2;30261 -2;34414 -1;34496 -1;34\
    513 -1;34627 -1;35469 -1;35520 -1;35530 -1;35602 -1;36408 -2;36490 -2;36507 -2;36621 -2;36690 \
    -1;36715 -1;36722 -1;36757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08128 B09408.80;25329 B09408.148;25511 B09408.97;25524 B09408.121;25598 B09408.98;29934 B09408\
    .133;30115 B09408.99;30137 B09408.122;30261 B09408.100;29934 B09408.139;30115 B09408.101;3013\
    7 B09408.123;30261 B09408.145;34414 B09408.134;34496 B09408.103;34513 B09408.124;34627 B09408.\
    104;35469 B09408.143;35520 B09408.105;35530 B09408.125;35602 B09408.106;36408 B09408.135;3649\
    0 B09408.107;36507 B09408.126;36621 B09408.108;36408 B09408.140;36490 B09408.109;36507 B09408.\
    127;36621 B09408.110;36690 B09408.136;36715 B09408.111;36722 B09408.128;36757 B09408.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08133 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-673471) 67108864, degreeTerms% "08133 1;08136 \
    -1;17417 -1;17635 -1;20595 -2;20777 -2;24049 -1;24111 -1;25527 -2;25599 -2;30142 -4;30264 -4;3\
    4520 -2;34634 -2;35534 -1;35606 -1;36514 -2;36628 -2;36723 -1;36758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08136 B09408.149;17417 B09408.81;17635 B09408.82;20595 B09408.83;20777 B09408.84;20595 B09408.\
    85;20777 B09408.86;24049 B09408.87;24111 B09408.88;25527 B09408.89;25599 B09408.90;30142 B0940\
    8.91;30264 B09408.92;30142 B09408.93;30264 B09408.144;34520 B09408.95;34634 B09408.96;25527 B0\
    9408.97;25599 B09408.98;30142 B09408.99;30264 B09408.100;30142 B09408.101;30264 B09408.145;345\
    20 B09408.103;34634 B09408.104;35534 B09408.105;35606 B09408.106;36514 B09408.107;36628 B09408\
    .108;36514 B09408.109;36628 B09408.110;36723 B09408.111;36758 B09408.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-673471) 67108864, degreeTerms% "08133 1;08136 \
    -1;17417 -1;17635 -1;20595 -2;20777 -2;24049 -1;24111 -1;25527 -2;25599 -2;30142 -4;30264 -4;3\
    4520 -2;34634 -2;35534 -1;35606 -1;36514 -2;36628 -2;36723 -1;36758 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08133 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (248441) 67108864, degreeTerms% "08133 1;08135 -\
    1;20382 -1;20595 -2;20777 -1;23928 -1;24049 -2;24111 -1;29939 -2;30142 -4;30264 -2;34421 -2;34\
    520 -4;34634 -2;36415 -1;36514 -2;36628 -1;36691 -1;36723 -2;36758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08135 B09408.146;20382 B09408.129;20595 B09408.83;20595 B09408.114;20777 B09408.84;23928 B0940\
    8.130;24049 B09408.87;24049 B09408.116;24111 B09408.88;29939 B09408.131;30142 B09408.91;30142 \
    B09408.118;30264 B09408.92;34421 B09408.132;34520 B09408.95;34520 B09408.120;34634 B09408.96;2\
    9939 B09408.133;30142 B09408.99;30142 B09408.122;30264 B09408.100;34421 B09408.134;34520 B0940\
    8.103;34520 B09408.124;34634 B09408.104;36415 B09408.135;36514 B09408.107;36514 B09408.126;366\
    28 B09408.108;36691 B09408.136;36723 B09408.111;36723 B09408.128;36758 B09408.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (248441) 67108864, degreeTerms% "08133 1;08135 -\
    1;20382 -1;20595 -2;20777 -1;23928 -1;24049 -2;24111 -1;29939 -2;30142 -4;30264 -2;34421 -2;34\
    520 -4;34634 -2;36415 -1;36514 -2;36628 -1;36691 -1;36723 -2;36758 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08133 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (13567) 16777216, degreeTerms% "08133 1;0813\
    4 -1;25332 -1;25527 -2;25599 -1;29939 -2;30142 -4;30264 -2;34421 -1;34520 -2;34634 -1;3547\
    3 -1;35534 -2;35606 -1;36415 -2;36514 -4;36628 -2;36691 -1;36723 -2;36758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08134 B09408.141;25332 B09408.142;25527 B09408.89;25527 B09408.117;25599 B09408.90;29939 B0940\
    8.131;30142 B09408.91;30142 B09408.118;30264 B09408.92;29939 B09408.138;30142 B09408.93;30142 \
    B09408.119;30264 B09408.144;34421 B09408.132;34520 B09408.95;34520 B09408.120;34634 B09408.96;\
    35473 B09408.143;35534 B09408.105;35534 B09408.125;35606 B09408.106;36415 B09408.135;36514 B09\
    408.107;36514 B09408.126;36628 B09408.108;36415 B09408.140;36514 B09408.109;36514 B09408.127;3\
    6628 B09408.110;36691 B09408.136;36723 B09408.111;36723 B09408.128;36758 B09408.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09584


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08133 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (13567) 16777216, degreeTerms% "08133 1;08134 -1;\
    25332 -1;25527 -2;25599 -1;29939 -2;30142 -4;30264 -2;34421 -1;34520 -2;34634 -1;35473 -1;3553\
    4 -2;35606 -1;36415 -2;36514 -4;36628 -2;36691 -1;36723 -2;36758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08134 B09408.141;25332 B09408.142;25527 B09408.89;25527 B09408.117;25599 B09408.90;29939 B0940\
    8.131;30142 B09408.91;30142 B09408.118;30264 B09408.92;29939 B09408.138;30142 B09408.93;30142 \
    B09408.119;30264 B09408.144;34421 B09408.132;34520 B09408.95;34520 B09408.120;34634 B09408.96;\
    35473 B09408.143;35534 B09408.105;35534 B09408.125;35606 B09408.106;36415 B09408.135;36514 B09\
    408.107;36514 B09408.126;36628 B09408.108;36415 B09408.140;36514 B09408.109;36514 B09408.127;3\
    6628 B09408.110;36691 B09408.136;36723 B09408.111;36723 B09408.128;36758 B09408.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08137 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1532647) 67108864, degreeTerms% "08137 1;08140 \
    -1;17418 -1;17636 -1;20598 -2;20779 -2;24053 -1;24113 -1;25528 -2;25601 -2;30145 -4;30266 -4;3\
    4521 -2;34635 -2;35535 -1;35607 -1;36515 -2;36629 -2;36724 -1;36759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08140 B09408.177;17418 B09408.178;17636 B09408.179;20598 B09408.180;20779 B09408.181;20598 B09\
    408.182;20779 B09408.183;24053 B09408.184;24113 B09408.185;25528 B09408.186;25601 B09408.187;3\
    0145 B09408.188;30266 B09408.189;30145 B09408.190;30266 B09408.191;34521 B09408.192;34635 B094\
    08.193;25528 B09408.194;25601 B09408.195;30145 B09408.196;30266 B09408.197;30145 B09408.198;30\
    266 B09408.199;34521 B09408.200;34635 B09408.201;35535 B09408.202;35607 B09408.203;36515 B0940\
    8.204;36629 B09408.205;36515 B09408.206;36629 B09408.207;36724 B09408.208;36759 B09408.209"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1532647) 67108864, degreeTerms% "08137 1;08140 \
    -1;17418 -1;17636 -1;20598 -2;20779 -2;24053 -1;24113 -1;25528 -2;25601 -2;30145 -4;30266 -4;3\
    4521 -2;34635 -2;35535 -1;35607 -1;36515 -2;36629 -2;36724 -1;36759 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08137 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1606745) 67108864, degreeTerms% "08137 1;08139 \
    -1;20385 -1;20598 -2;20779 -1;23932 -1;24053 -2;24113 -1;29942 -2;30145 -4;30266 -2;34422 -2;3\
    4521 -4;34635 -2;36416 -1;36515 -2;36629 -1;36692 -1;36724 -2;36759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08139 B09408.210;20385 B09408.211;20598 B09408.180;20598 B09408.212;20779 B09408.181;23932 B09\
    408.213;24053 B09408.184;24053 B09408.214;24113 B09408.185;29942 B09408.215;30145 B09408.188;3\
    0145 B09408.216;30266 B09408.189;34422 B09408.217;34521 B09408.192;34521 B09408.218;34635 B094\
    08.193;29942 B09408.219;30145 B09408.196;30145 B09408.220;30266 B09408.197;34422 B09408.221;34\
    521 B09408.200;34521 B09408.222;34635 B09408.201;36416 B09408.223;36515 B09408.204;36515 B0940\
    8.224;36629 B09408.205;36692 B09408.225;36724 B09408.208;36724 B09408.226;36759 B09408.209"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1606745) 67108864, degreeTerms% "08137 1;08139 \
    -1;20385 -1;20598 -2;20779 -1;23932 -1;24053 -2;24113 -1;29942 -2;30145 -4;30266 -2;34422 -2;3\
    4521 -4;34635 -2;36416 -1;36515 -2;36629 -1;36692 -1;36724 -2;36759 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08137 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1324853) 67108864, degreeTerms% "08137 1;08138 \
    -1;25333 -1;25528 -2;25601 -1;29942 -2;30145 -4;30266 -2;34422 -1;34521 -2;34635 -1;35474 -1;3\
    5535 -2;35607 -1;36416 -2;36515 -4;36629 -2;36692 -1;36724 -2;36759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08138 B09408.227;25333 B09408.228;25528 B09408.186;25528 B09408.229;25601 B09408.187;29942 B09\
    408.215;30145 B09408.188;30145 B09408.216;30266 B09408.189;29942 B09408.230;30145 B09408.190;3\
    0145 B09408.231;30266 B09408.191;34422 B09408.217;34521 B09408.192;34521 B09408.218;34635 B094\
    08.193;35474 B09408.232;35535 B09408.202;35535 B09408.233;35607 B09408.203;36416 B09408.223;36\
    515 B09408.204;36515 B09408.224;36629 B09408.205;36416 B09408.234;36515 B09408.206;36515 B0940\
    8.235;36629 B09408.207;36692 B09408.225;36724 B09408.208;36724 B09408.226;36759 B09408.209"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1324853) 67108864, degreeTerms% "08137 1;08138 \
    -1;25333 -1;25528 -2;25601 -1;29942 -2;30145 -4;30266 -2;34422 -1;34521 -2;34635 -1;35474 -1;3\
    5535 -2;35607 -1;36416 -2;36515 -4;36629 -2;36692 -1;36724 -2;36759 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08141 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-364533) 33554432, degreeTerms% "08141 1;08146 -\
    1;17419 -1;17637 -1;20599 -1;20780 -1;20600 -1;20781 -1;24054 -1;24114 -1;25530 -2;25602 -2;30\
    146 -2;30267 -2;30149 -2;30268 -2;34523 -2;34637 -2;35537 -1;35609 -1;36517 -1;36631 -1;36518 \
    -1;36632 -1;36726 -1;36761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08146 B09408.236;17419 B09408.178;17637 B09408.179;20599 B09408.180;20780 B09408.181;20600 B09\
    408.182;20781 B09408.183;24054 B09408.184;24114 B09408.185;25530 B09408.186;25602 B09408.237;3\
    0146 B09408.188;30267 B09408.189;30149 B09408.190;30268 B09408.238;34523 B09408.192;34637 B094\
    08.193;25530 B09408.194;25602 B09408.239;30146 B09408.196;30267 B09408.197;30149 B09408.198;30\
    268 B09408.240;34523 B09408.200;34637 B09408.201;35537 B09408.202;35609 B09408.203;36517 B0940\
    8.204;36631 B09408.205;36518 B09408.206;36632 B09408.207;36726 B09408.208;36761 B09408.209"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08141 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-830483) 67108864, degreeTerms% "08141 1;08145 -\
    1;17422 -1;17637 -1;20603 -1;20780 -1;20604 -1;20781 -1;24057 -1;24114 -1;25534 -2;25602 -2;30\
    151 -2;30267 -2;30153 -2;30268 -2;34526 -2;34637 -2;35539 -1;35609 -1;36520 -1;36631 -1;36521 \
    -1;36632 -1;36728 -1;36761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08145 B09408.236;17422 B09408.241;17637 B09408.179;20603 B09408.212;20780 B09408.181;20604 B09\
    408.242;20781 B09408.183;24057 B09408.214;24114 B09408.185;25534 B09408.229;25602 B09408.237;3\
    0151 B09408.216;30267 B09408.189;30153 B09408.231;30268 B09408.238;34526 B09408.218;34637 B094\
    08.193;25534 B09408.243;25602 B09408.239;30151 B09408.220;30267 B09408.197;30153 B09408.244;30\
    268 B09408.240;34526 B09408.222;34637 B09408.201;35539 B09408.233;35609 B09408.203;36520 B0940\
    8.224;36631 B09408.205;36521 B09408.235;36632 B09408.207;36728 B09408.226;36761 B09408.209"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08141 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-657345) 67108864, degreeTerms% "08141 1;08144 -\
    1;20386 -1;20599 -1;20603 -1;20780 -1;23933 -1;24054 -1;24057 -1;24114 -1;29943 -2;30146 -2;30\
    151 -2;30267 -2;34423 -2;34523 -2;34526 -2;34637 -2;36417 -1;36517 -1;36520 -1;36631 -1;36693 \
    -1;36726 -1;36728 -1;36761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08144 B09408.236;20386 B09408.211;20599 B09408.180;20603 B09408.212;20780 B09408.181;23933 B09\
    408.213;24054 B09408.184;24057 B09408.214;24114 B09408.185;29943 B09408.215;30146 B09408.188;3\
    0151 B09408.216;30267 B09408.189;34423 B09408.217;34523 B09408.192;34526 B09408.218;34637 B094\
    08.193;29943 B09408.219;30146 B09408.196;30151 B09408.220;30267 B09408.197;34423 B09408.221;34\
    523 B09408.200;34526 B09408.222;34637 B09408.201;36417 B09408.223;36517 B09408.204;36520 B0940\
    8.224;36631 B09408.205;36693 B09408.225;36726 B09408.208;36728 B09408.226;36761 B09408.209"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08141 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-569625) 67108864, degreeTerms% "08141 1;08143 \
    -1;20387 -1;20600 -1;20604 -1;20781 -1;23933 -1;24054 -1;24057 -1;24114 -1;29945 -2;30149 -2;3\
    0153 -2;30268 -2;34423 -2;34523 -2;34526 -2;34637 -2;36418 -1;36518 -1;36521 -1;36632 -1;3669\
    3 -1;36726 -1;36728 -1;36761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08143 B09408.236;20387 B09408.245;20600 B09408.182;20604 B09408.242;20781 B09408.183;23933 B09\
    408.213;24054 B09408.184;24057 B09408.214;24114 B09408.185;29945 B09408.230;30149 B09408.190;3\
    0153 B09408.231;30268 B09408.238;34423 B09408.217;34523 B09408.192;34526 B09408.218;34637 B094\
    08.193;29945 B09408.246;30149 B09408.198;30153 B09408.244;30268 B09408.240;34423 B09408.221;34\
    523 B09408.200;34526 B09408.222;34637 B09408.201;36418 B09408.234;36518 B09408.206;36521 B0940\
    8.235;36632 B09408.207;36693 B09408.225;36726 B09408.208;36728 B09408.226;36761 B09408.209"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08141 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-351075) 67108864, degreeTerms% "08141 1;08\
    142 -1;25335 -1;25530 -1;25534 -1;25602 -1;29943 -1;30146 -1;30151 -1;30267 -1;29945 -1;30\
    149 -1;30153 -1;30268 -1;34423 -1;34523 -1;34526 -1;34637 -1;35475 -1;35537 -1;35539 -1;35\
    609 -1;36417 -1;36517 -1;36520 -1;36631 -1;36418 -1;36518 -1;36521 -1;36632 -1;36693 -1;36\
    726 -1;36728 -1;36761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08142 B09408.227;25335 B09408.228;25530 B09408.186;25534 B09408.229;25602 B09408.237;29943 B09\
    408.215;30146 B09408.188;30151 B09408.216;30267 B09408.189;29945 B09408.230;30149 B09408.190;3\
    0153 B09408.231;30268 B09408.238;34423 B09408.217;34523 B09408.192;34526 B09408.218;34637 B094\
    08.193;35475 B09408.232;35537 B09408.202;35539 B09408.233;35609 B09408.203;36417 B09408.223;36\
    517 B09408.204;36520 B09408.224;36631 B09408.205;36418 B09408.234;36518 B09408.206;36521 B0940\
    8.235;36632 B09408.207;36693 B09408.225;36726 B09408.208;36728 B09408.226;36761 B09408.209"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-351075) 67108864, degreeTerms% "08141 1;08\
    142 -1;25335 -1;25530 -1;25534 -1;25602 -1;29943 -1;30146 -1;30151 -1;30267 -1;29945 -1;30\
    149 -1;30153 -1;30268 -1;34423 -1;34523 -1;34526 -1;34637 -1;35475 -1;35537 -1;35539 -1;35\
    609 -1;36417 -1;36517 -1;36520 -1;36631 -1;36418 -1;36518 -1;36521 -1;36632 -1;36693 -1;36\
    726 -1;36728 -1;36761 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08147 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-119019) 67108864, degreeTerms% "08147 1;08152 \
    -1;17420 -1;17638 -1;20602 -2;20782 -2;24056 -1;24115 -1;25529 -1;25602 -1;30148 -2;30268 -2;3\
    4524 -1;34638 -1;25532 -1;25603 -1;30150 -2;30269 -2;34525 -1;34639 -1;35538 -1;35610 -1;3651\
    9 -2;36633 -2;36727 -1;36762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08152 B09408.236;17420 B09408.178;17638 B09408.179;20602 B09408.180;20782 B09408.181;20602 B09\
    408.182;20782 B09408.183;24056 B09408.184;24115 B09408.185;25529 B09408.186;25602 B09408.187;3\
    0148 B09408.188;30268 B09408.189;30148 B09408.190;30268 B09408.191;34524 B09408.192;34638 B094\
    08.193;25532 B09408.194;25603 B09408.195;30150 B09408.196;30269 B09408.197;30150 B09408.198;30\
    269 B09408.199;34525 B09408.200;34639 B09408.201;35538 B09408.202;35610 B09408.203;36519 B0940\
    8.204;36633 B09408.205;36519 B09408.206;36633 B09408.207;36727 B09408.208;36762 B09408.209"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08147 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-142585) 33554432, degreeTerms% "08147 1;08151 \
    -1;17423 -1;17638 -1;20605 -2;20782 -2;24058 -1;24115 -1;25533 -1;25602 -1;30152 -2;30268 -2;3\
    4527 -1;34638 -1;25535 -1;25603 -1;30154 -2;30269 -2;34528 -1;34639 -1;35540 -1;35610 -1;3652\
    2 -2;36633 -2;36729 -1;36762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08151 B09408.236;17423 B09408.241;17638 B09408.179;20605 B09408.212;20782 B09408.181;20605 B09\
    408.242;20782 B09408.183;24058 B09408.214;24115 B09408.185;25533 B09408.229;25602 B09408.187;3\
    0152 B09408.216;30268 B09408.189;30152 B09408.231;30268 B09408.191;34527 B09408.218;34638 B094\
    08.193;25535 B09408.243;25603 B09408.195;30154 B09408.220;30269 B09408.197;30154 B09408.244;30\
    269 B09408.199;34528 B09408.222;34639 B09408.201;35540 B09408.233;35610 B09408.203;36522 B0940\
    8.224;36633 B09408.205;36522 B09408.235;36633 B09408.207;36729 B09408.226;36762 B09408.209"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08147 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-550055) 67108864, degreeTerms% "08147 1;08\
    150 -1;20388 -1;20602 -1;20605 -1;20782 -1;23934 -1;24056 -1;24058 -1;24115 -1;29944 -1;30\
    148 -1;30152 -1;30268 -1;34424 -1;34524 -1;34527 -1;34638 -1;29946 -1;30150 -1;30154 -1;30\
    269 -1;34425 -1;34525 -1;34528 -1;34639 -1;36419 -1;36519 -1;36522 -1;36633 -1;36694 -1;36\
    727 -1;36729 -1;36762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08150 B09408.210;20388 B09408.211;20602 B09408.180;20605 B09408.212;20782 B09408.181;23934 B09\
    408.213;24056 B09408.184;24058 B09408.214;24115 B09408.185;29944 B09408.215;30148 B09408.188;3\
    0152 B09408.216;30268 B09408.189;34424 B09408.217;34524 B09408.192;34527 B09408.218;34638 B094\
    08.193;29946 B09408.219;30150 B09408.196;30154 B09408.220;30269 B09408.197;34425 B09408.221;34\
    525 B09408.200;34528 B09408.222;34639 B09408.201;36419 B09408.223;36519 B09408.204;36522 B0940\
    8.224;36633 B09408.205;36694 B09408.225;36727 B09408.208;36729 B09408.226;36762 B09408.209"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09584
end
end
end

/- ENReplay.Batches.Degree.B0150 -/
section
/- ENReplay.Batches.Degree.B0150 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09600


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08147 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-550055) 67108864, degreeTerms% "08147 1;08150 -\
    1;20388 -1;20602 -1;20605 -1;20782 -1;23934 -1;24056 -1;24058 -1;24115 -1;29944 -1;30148 -1;30\
    152 -1;30268 -1;34424 -1;34524 -1;34527 -1;34638 -1;29946 -1;30150 -1;30154 -1;30269 -1;34425 \
    -1;34525 -1;34528 -1;34639 -1;36419 -1;36519 -1;36522 -1;36633 -1;36694 -1;36727 -1;36729 -1;3\
    6762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08150 B09600.0;20388 B09600.1;20602 B09600.2;20605 B09600.3;20782 B09600.4;23934 B09600.5;2405\
    6 B09600.6;24058 B09600.7;24115 B09600.8;29944 B09600.9;30148 B09600.10;30152 B09600.11;30268 \
    B09600.12;34424 B09600.13;34524 B09600.14;34527 B09600.15;34638 B09600.16;29946 B09600.17;3015\
    0 B09600.18;30154 B09600.19;30269 B09600.20;34425 B09600.21;34525 B09600.22;34528 B09600.23;34\
    639 B09600.24;36419 B09600.25;36519 B09600.26;36522 B09600.27;36633 B09600.28;36694 B09600.29;\
    36727 B09600.30;36729 B09600.31;36762 B09600.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08147 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-123849) 67108864, degreeTerms% "08147 1;08149 -\
    1;25334 -1;25529 -1;25533 -1;25602 -1;29944 -2;30148 -2;30152 -2;30268 -2;34424 -1;34524 -1;34\
    527 -1;34638 -1;35476 -1;35538 -1;35540 -1;35610 -1;36419 -2;36519 -2;36522 -2;36633 -2;36694 \
    -1;36727 -1;36729 -1;36762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08149 B09600.33;25334 B09600.34;25529 B09600.35;25533 B09600.36;25602 B09600.37;29944 B09\
      600.9;30148 B09600.10;30152 B09600.11;30268 B09600.12;29944 B09600.38;30148 B09600.39;30\
      152 B09600.40;30268 B09600.41;34424 B09600.13;34524 B09600.14;34527 B09600.15;34638 B096\
      00.16;35476 B09600.42;35538 B09600.43;35540 B09600.44;35610 B09600.45;36419 B09600.25;36\
      519 B09600.26;36522 B09600.27;36633 B09600.28;36419 B09600.46;36519 B09600.47;36522 B096\
      00.48;36633 B09600.49;36694 B09600.29;36727 B09600.30;36729 B09600.31;36762 B09600.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08147 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-413845) 67108864, degreeTerms% "08147 1;08148 -\
    1;25336 -1;25532 -1;25535 -1;25603 -1;29946 -2;30150 -2;30154 -2;30269 -2;34425 -1;34525 -1;34\
    528 -1;34639 -1;35476 -1;35538 -1;35540 -1;35610 -1;36419 -2;36519 -2;36522 -2;36633 -2;36694 \
    -1;36727 -1;36729 -1;36762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08148 B09600.33;25336 B09600.50;25532 B09600.51;25535 B09600.52;25603 B09600.53;29946 B09600.1\
    7;30150 B09600.18;30154 B09600.19;30269 B09600.20;29946 B09600.54;30150 B09600.55;30154 B09600\
    .56;30269 B09600.57;34425 B09600.21;34525 B09600.22;34528 B09600.23;34639 B09600.24;35476 B096\
    00.42;35538 B09600.43;35540 B09600.44;35610 B09600.45;36419 B09600.25;36519 B09600.26;36522 B0\
    9600.27;36633 B09600.28;36419 B09600.46;36519 B09600.47;36522 B09600.48;36633 B09600.49;36694 \
    B09600.29;36727 B09600.30;36729 B09600.31;36762 B09600.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08153 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-13613) 33554432, degreeTerms% "08153 1;0815\
    6 -1;17424 -1;17639 -1;20606 -2;20783 -2;24059 -1;24116 -1;25537 -2;25604 -2;30156 -4;3027\
    1 -4;34531 -2;34642 -2;35542 -1;35612 -1;36525 -2;36636 -2;36732 -1;36765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08156 B09600.58;17424 B09600.59;17639 B09600.60;20606 B09600.2;20783 B09600.4;20606 B09600.61;\
    20783 B09600.62;24059 B09600.6;24116 B09600.8;25537 B09600.35;25604 B09600.63;30156 B09600.10;\
    30271 B09600.12;30156 B09600.39;30271 B09600.41;34531 B09600.14;34642 B09600.16;25537 B09600.5\
    1;25604 B09600.64;30156 B09600.18;30271 B09600.20;30156 B09600.55;30271 B09600.57;34531 B09600\
    .22;34642 B09600.24;35542 B09600.43;35612 B09600.45;36525 B09600.26;36636 B09600.28;36525 B096\
    00.47;36636 B09600.49;36732 B09600.30;36765 B09600.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-13613) 33554432, degreeTerms% "08153 1;0815\
    6 -1;17424 -1;17639 -1;20606 -2;20783 -2;24059 -1;24116 -1;25537 -2;25604 -2;30156 -4;3027\
    1 -4;34531 -2;34642 -2;35542 -1;35612 -1;36525 -2;36636 -2;36732 -1;36765 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08153 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-86101) 8388608, degreeTerms% "08153 1;08155 -1;\
    20389 -1;20606 -2;20783 -1;23935 -1;24059 -2;24116 -1;29948 -2;30156 -4;30271 -2;34428 -2;3453\
    1 -4;34642 -2;36422 -1;36525 -2;36636 -1;36697 -1;36732 -2;36765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08155 B09600.0;20389 B09600.1;20606 B09600.2;20606 B09600.3;20783 B09600.4;23935 B09600.5;2405\
    9 B09600.6;24059 B09600.7;24116 B09600.8;29948 B09600.9;30156 B09600.10;30156 B09600.11;30271 \
    B09600.12;34428 B09600.13;34531 B09600.14;34531 B09600.15;34642 B09600.16;29948 B09600.17;3015\
    6 B09600.18;30156 B09600.19;30271 B09600.20;34428 B09600.21;34531 B09600.22;34531 B09600.23;34\
    642 B09600.24;36422 B09600.25;36525 B09600.26;36525 B09600.27;36636 B09600.28;36697 B09600.29;\
    36732 B09600.30;36732 B09600.31;36765 B09600.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-86101) 8388608, degreeTerms% "08153 1;08155 -1;\
    20389 -1;20606 -2;20783 -1;23935 -1;24059 -2;24116 -1;29948 -2;30156 -4;30271 -2;34428 -2;3453\
    1 -4;34642 -2;36422 -1;36525 -2;36636 -1;36697 -1;36732 -2;36765 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08153 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-212237) 67108864, degreeTerms% "08153 1;08154 -\
    1;25338 -1;25537 -2;25604 -1;29948 -2;30156 -4;30271 -2;34428 -1;34531 -2;34642 -1;35478 -1;35\
    542 -2;35612 -1;36422 -2;36525 -4;36636 -2;36697 -1;36732 -2;36765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08154 B09600.65;25338 B09600.34;25537 B09600.35;25537 B09600.36;25604 B09600.63;29948 B09\
      600.9;30156 B09600.10;30156 B09600.11;30271 B09600.12;29948 B09600.38;30156 B09600.39;30\
      156 B09600.40;30271 B09600.41;34428 B09600.13;34531 B09600.14;34531 B09600.15;34642 B096\
      00.16;35478 B09600.42;35542 B09600.43;35542 B09600.44;35612 B09600.45;36422 B09600.25;36\
      525 B09600.26;36525 B09600.27;36636 B09600.28;36422 B09600.46;36525 B09600.47;36525 B096\
      00.48;36636 B09600.49;36697 B09600.29;36732 B09600.30;36732 B09600.31;36765 B09600.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-212237) 67108864, degreeTerms% "08153 1;08154 -\
    1;25338 -1;25537 -2;25604 -1;29948 -2;30156 -4;30271 -2;34428 -1;34531 -2;34642 -1;35478 -1;35\
    542 -2;35612 -1;36422 -2;36525 -4;36636 -2;36697 -1;36732 -2;36765 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08157 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1205373) 33554432, degreeTerms% "08157 1;08162 \
    -1;17425 -1;17640 -1;20608 -1;20784 -1;20617 -1;20791 -1;24061 -1;24117 -1;25547 -2;25605 -2;3\
    0158 -2;30272 -2;30191 -2;30285 -2;34542 -2;34654 -2;35550 -1;35621 -1;36536 -1;36648 -1;3654\
    5 -1;36657 -1;36733 -1;36766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08162 B09600.33;17425 B09600.59;17640 B09600.60;20608 B09600.2;20784 B09600.4;20617 B09600.61;\
    20791 B09600.62;24061 B09600.6;24117 B09600.8;25547 B09600.35;25605 B09600.63;30158 B09600.10;\
    30272 B09600.12;30191 B09600.39;30285 B09600.66;34542 B09600.14;34654 B09600.16;25547 B09600.5\
    1;25605 B09600.64;30158 B09600.18;30272 B09600.20;30191 B09600.55;30285 B09600.67;34542 B09600\
    .22;34654 B09600.24;35550 B09600.43;35621 B09600.45;36536 B09600.26;36648 B09600.28;36545 B096\
    00.47;36657 B09600.49;36733 B09600.30;36766 B09600.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08157 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2640547) 67108864, degreeTerms% "08157 1;0\
    8161 -1;17444 -1;17640 -1;20640 -1;20784 -1;20645 -1;20791 -1;24084 -1;24117 -1;25575 -2;2\
    5605 -2;30208 -2;30272 -2;30221 -2;30285 -2;34569 -2;34654 -2;35566 -1;35621 -1;36563 -1;3\
    6648 -1;36569 -1;36657 -1;36746 -1;36766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08161 B09600.33;17444 B09600.68;17640 B09600.60;20640 B09600.3;20784 B09600.4;20645 B09600.69;\
    20791 B09600.62;24084 B09600.7;24117 B09600.8;25575 B09600.36;25605 B09600.63;30208 B09600.11;\
    30272 B09600.12;30221 B09600.40;30285 B09600.66;34569 B09600.15;34654 B09600.16;25575 B09600.5\
    2;25605 B09600.64;30208 B09600.19;30272 B09600.20;30221 B09600.56;30285 B09600.67;34569 B09600\
    .23;34654 B09600.24;35566 B09600.44;35621 B09600.45;36563 B09600.27;36648 B09600.28;36569 B096\
    00.48;36657 B09600.49;36746 B09600.31;36766 B09600.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08157 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2886139) 67108864, degreeTerms% "08157 1;0\
    8160 -1;20391 -1;20608 -1;20640 -1;20784 -1;23937 -1;24061 -1;24084 -1;24117 -1;29950 -2;3\
    0158 -2;30208 -2;30272 -2;34429 -2;34542 -2;34569 -2;34654 -2;36423 -1;36536 -1;36563 -1;3\
    6648 -1;36698 -1;36733 -1;36746 -1;36766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08160 B09600.33;20391 B09600.1;20608 B09600.2;20640 B09600.3;20784 B09600.4;23937 B09600.5;240\
    61 B09600.6;24084 B09600.7;24117 B09600.8;29950 B09600.9;30158 B09600.10;30208 B09600.11;3027\
    2 B09600.12;34429 B09600.13;34542 B09600.14;34569 B09600.15;34654 B09600.16;29950 B09600.17;30\
    158 B09600.18;30208 B09600.19;30272 B09600.20;34429 B09600.21;34542 B09600.22;34569 B09600.23;\
    34654 B09600.24;36423 B09600.25;36536 B09600.26;36563 B09600.27;36648 B09600.28;36698 B09600.2\
    9;36733 B09600.30;36746 B09600.31;36766 B09600.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08157 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-633045) 16777216, degreeTerms% "08157 1;08159 \
    -1;20399 -1;20617 -1;20645 -1;20791 -1;23937 -1;24061 -1;24084 -1;24117 -1;29970 -2;30191 -2;3\
    0221 -2;30285 -2;34429 -2;34542 -2;34569 -2;34654 -2;36432 -1;36545 -1;36569 -1;36657 -1;3669\
    8 -1;36733 -1;36746 -1;36766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08159 B09600.33;20399 B09600.70;20617 B09600.61;20645 B09600.69;20791 B09600.62;23937 B09\
      600.5;24061 B09600.6;24084 B09600.7;24117 B09600.8;29970 B09600.38;30191 B09600.39;3022\
      1 B09600.40;30285 B09600.66;34429 B09600.13;34542 B09600.14;34569 B09600.15;34654 B09600\
      .16;29970 B09600.54;30191 B09600.55;30221 B09600.56;30285 B09600.67;34429 B09600.21;3454\
      2 B09600.22;34569 B09600.23;34654 B09600.24;36432 B09600.46;36545 B09600.47;36569 B09600\
      .48;36657 B09600.49;36698 B09600.29;36733 B09600.30;36746 B09600.31;36766 B09600.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08157 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-449781) 67108864, degreeTerms% "08157 1;08\
    158 -1;25347 -1;25547 -1;25575 -1;25605 -1;29950 -1;30158 -1;30208 -1;30272 -1;29970 -1;30\
    191 -1;30221 -1;30285 -1;34429 -1;34542 -1;34569 -1;34654 -1;35479 -1;35550 -1;35566 -1;35\
    621 -1;36423 -1;36536 -1;36563 -1;36648 -1;36432 -1;36545 -1;36569 -1;36657 -1;36698 -1;36\
    733 -1;36746 -1;36766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08158 B09600.65;25347 B09600.34;25547 B09600.35;25575 B09600.36;25605 B09600.63;29950 B09\
      600.9;30158 B09600.10;30208 B09600.11;30272 B09600.12;29970 B09600.38;30191 B09600.39;30\
      221 B09600.40;30285 B09600.66;34429 B09600.13;34542 B09600.14;34569 B09600.15;34654 B096\
      00.16;35479 B09600.42;35550 B09600.43;35566 B09600.44;35621 B09600.45;36423 B09600.25;36\
      536 B09600.26;36563 B09600.27;36648 B09600.28;36432 B09600.46;36545 B09600.47;36569 B096\
      00.48;36657 B09600.49;36698 B09600.29;36733 B09600.30;36746 B09600.31;36766 B09600.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-449781) 67108864, degreeTerms% "08157 1;08\
    158 -1;25347 -1;25547 -1;25575 -1;25605 -1;29950 -1;30158 -1;30208 -1;30272 -1;29970 -1;30\
    191 -1;30221 -1;30285 -1;34429 -1;34542 -1;34569 -1;34654 -1;35479 -1;35550 -1;35566 -1;35\
    621 -1;36423 -1;36536 -1;36563 -1;36648 -1;36432 -1;36545 -1;36569 -1;36657 -1;36698 -1;36\
    733 -1;36746 -1;36766 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08163 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-677843) 33554432, degreeTerms% "08163 1;08167 \
    -1;17426 -1;17641 -1;20609 -2;20785 -2;24062 -1;24118 -1;25548 -2;25607 -2;30161 -4;30275 -4;3\
    4543 -2;34655 -2;35551 -1;35622 -1;36537 -2;36649 -2;36734 -1;36767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08167 B09600.33;17426 B09600.59;17641 B09600.60;20609 B09600.2;20785 B09600.4;20609 B09600.61;\
    20785 B09600.62;24062 B09600.6;24118 B09600.8;25548 B09600.35;25607 B09600.63;30161 B09600.10;\
    30275 B09600.12;30161 B09600.39;30275 B09600.41;34543 B09600.14;34655 B09600.16;25548 B09600.5\
    1;25607 B09600.64;30161 B09600.18;30275 B09600.20;30161 B09600.55;30275 B09600.57;34543 B09600\
    .22;34655 B09600.24;35551 B09600.43;35622 B09600.45;36537 B09600.26;36649 B09600.28;36537 B096\
    00.47;36649 B09600.49;36734 B09600.30;36767 B09600.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09616


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08163 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-332083) 16777216, degreeTerms% "08163 1;08166 -\
    1;17445 -1;17641 -1;20641 -2;20785 -2;24085 -1;24118 -1;25576 -2;25607 -2;30210 -4;30275 -4;34\
    570 -2;34655 -2;35567 -1;35622 -1;36564 -2;36649 -2;36747 -1;36767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08166 B09600.33;17445 B09600.68;17641 B09600.60;20641 B09600.3;20785 B09600.4;20641 B09600.69;\
    20785 B09600.62;24085 B09600.7;24118 B09600.8;25576 B09600.36;25607 B09600.63;30210 B09600.11;\
    30275 B09600.12;30210 B09600.40;30275 B09600.41;34570 B09600.15;34655 B09600.16;25576 B09600.5\
    2;25607 B09600.64;30210 B09600.19;30275 B09600.20;30210 B09600.56;30275 B09600.57;34570 B09600\
    .23;34655 B09600.24;35567 B09600.44;35622 B09600.45;36564 B09600.27;36649 B09600.28;36564 B096\
    00.48;36649 B09600.49;36747 B09600.31;36767 B09600.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08163 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1175513) 67108864, degreeTerms% "08163 1;08165 \
    -1;20392 -1;20609 -1;20641 -1;20785 -1;23938 -1;24062 -1;24085 -1;24118 -1;29952 -2;30161 -2;3\
    0210 -2;30275 -2;34430 -2;34543 -2;34570 -2;34655 -2;36424 -1;36537 -1;36564 -1;36649 -1;3669\
    9 -1;36734 -1;36747 -1;36767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08165 B09600.0;20392 B09600.1;20609 B09600.2;20641 B09600.3;20785 B09600.4;23938 B09600.5;2406\
    2 B09600.6;24085 B09600.7;24118 B09600.8;29952 B09600.9;30161 B09600.10;30210 B09600.11;30275 \
    B09600.12;34430 B09600.13;34543 B09600.14;34570 B09600.15;34655 B09600.16;29952 B09600.17;3016\
    1 B09600.18;30210 B09600.19;30275 B09600.20;34430 B09600.21;34543 B09600.22;34570 B09600.23;34\
    655 B09600.24;36424 B09600.25;36537 B09600.26;36564 B09600.27;36649 B09600.28;36699 B09600.29;\
    36734 B09600.30;36747 B09600.31;36767 B09600.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1175513) 67108864, degreeTerms% "08163 1;08165 \
    -1;20392 -1;20609 -1;20641 -1;20785 -1;23938 -1;24062 -1;24085 -1;24118 -1;29952 -2;30161 -2;3\
    0210 -2;30275 -2;34430 -2;34543 -2;34570 -2;34655 -2;36424 -1;36537 -1;36564 -1;36649 -1;3669\
    9 -1;36734 -1;36747 -1;36767 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08163 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-27193) 16777216, degreeTerms% "08163 1;0816\
    4 -1;25348 -1;25548 -1;25576 -1;25607 -1;29952 -2;30161 -2;30210 -2;30275 -2;34430 -1;3454\
    3 -1;34570 -1;34655 -1;35480 -1;35551 -1;35567 -1;35622 -1;36424 -2;36537 -2;36564 -2;3664\
    9 -2;36699 -1;36734 -1;36747 -1;36767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08164 B09600.65;25348 B09600.34;25548 B09600.35;25576 B09600.36;25607 B09600.63;29952 B09\
      600.9;30161 B09600.10;30210 B09600.11;30275 B09600.12;29952 B09600.38;30161 B09600.39;30\
      210 B09600.40;30275 B09600.41;34430 B09600.13;34543 B09600.14;34570 B09600.15;34655 B096\
      00.16;35480 B09600.42;35551 B09600.43;35567 B09600.44;35622 B09600.45;36424 B09600.25;36\
      537 B09600.26;36564 B09600.27;36649 B09600.28;36424 B09600.46;36537 B09600.47;36564 B096\
      00.48;36649 B09600.49;36699 B09600.29;36734 B09600.30;36747 B09600.31;36767 B09600.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-27193) 16777216, degreeTerms% "08163 1;0816\
    4 -1;25348 -1;25548 -1;25576 -1;25607 -1;29952 -2;30161 -2;30210 -2;30275 -2;34430 -1;3454\
    3 -1;34570 -1;34655 -1;35480 -1;35551 -1;35567 -1;35622 -1;36424 -2;36537 -2;36564 -2;3664\
    9 -2;36699 -1;36734 -1;36747 -1;36767 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08168 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1940291) 67108864, degreeTerms% "08168 1;08\
    174 -1;17427 -1;17642 -1;20611 -1;20786 -1;20619 -1;20793 -1;24064 -1;24119 -1;25539 -1;25\
    606 -1;30160 -1;30274 -1;30182 -1;30286 -1;34544 -1;34656 -1;25550 -1;25608 -1;30162 -1;30\
    276 -1;30192 -1;30287 -1;34545 -1;34657 -1;35552 -1;35623 -1;36538 -1;36650 -1;36546 -1;36\
    658 -1;36735 -1;36768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08174 B09600.33;17427 B09600.59;17642 B09600.60;20611 B09600.2;20786 B09600.4;20619 B09600.61;\
    20793 B09600.62;24064 B09600.6;24119 B09600.8;25539 B09600.35;25606 B09600.37;30160 B09600.10;\
    30274 B09600.12;30182 B09600.39;30286 B09600.41;34544 B09600.14;34656 B09600.16;25550 B09600.5\
    1;25608 B09600.64;30162 B09600.18;30276 B09600.20;30192 B09600.55;30287 B09600.67;34545 B09600\
    .22;34657 B09600.24;35552 B09600.43;35623 B09600.45;36538 B09600.26;36650 B09600.28;36546 B096\
    00.47;36658 B09600.49;36735 B09600.30;36768 B09600.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08168 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-937999) 67108864, degreeTerms% "08168 1;08173 -\
    1;17446 -1;17642 -1;20642 -1;20786 -1;20646 -1;20793 -1;24086 -1;24119 -1;25571 -1;25606 -1;30\
    209 -1;30274 -1;30216 -1;30286 -1;34571 -1;34656 -1;25577 -1;25608 -1;30211 -1;30276 -1;30222 \
    -1;30287 -1;34572 -1;34657 -1;35568 -1;35623 -1;36565 -1;36650 -1;36570 -1;36658 -1;36748 -1;3\
    6768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08173 B09600.33;17446 B09600.68;17642 B09600.60;20642 B09600.3;20786 B09600.4;20646 B09600.69;\
    20793 B09600.62;24086 B09600.7;24119 B09600.8;25571 B09600.36;25606 B09600.37;30209 B09600.11;\
    30274 B09600.12;30216 B09600.40;30286 B09600.41;34571 B09600.15;34656 B09600.16;25577 B09600.5\
    2;25608 B09600.64;30211 B09600.19;30276 B09600.20;30222 B09600.56;30287 B09600.67;34572 B09600\
    .23;34657 B09600.24;35568 B09600.44;35623 B09600.45;36565 B09600.27;36650 B09600.28;36570 B096\
    00.48;36658 B09600.49;36748 B09600.31;36768 B09600.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08168 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-22915) 1048576, degreeTerms% "08168 1;0817\
    2 -1;20393 -1;20611 -1;20642 -1;20786 -1;23939 -1;24064 -1;24086 -1;24119 -1;29951 -1;3016\
    0 -1;30209 -1;30274 -1;34431 -1;34544 -1;34571 -1;34656 -1;29953 -1;30162 -1;30211 -1;3027\
    6 -1;34432 -1;34545 -1;34572 -1;34657 -1;36425 -1;36538 -1;36565 -1;36650 -1;36700 -1;3673\
    5 -1;36748 -1;36768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08172 B09600.33;20393 B09600.1;20611 B09600.2;20642 B09600.3;20786 B09600.4;23939 B09600.5;240\
    64 B09600.6;24086 B09600.7;24119 B09600.8;29951 B09600.9;30160 B09600.10;30209 B09600.11;3027\
    4 B09600.12;34431 B09600.13;34544 B09600.14;34571 B09600.15;34656 B09600.16;29953 B09600.17;30\
    162 B09600.18;30211 B09600.19;30276 B09600.20;34432 B09600.21;34545 B09600.22;34572 B09600.23;\
    34657 B09600.24;36425 B09600.25;36538 B09600.26;36565 B09600.27;36650 B09600.28;36700 B09600.2\
    9;36735 B09600.30;36748 B09600.31;36768 B09600.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08168 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-272177) 16777216, degreeTerms% "08168 1;08171 -\
    1;20400 -1;20619 -1;20646 -1;20793 -1;23939 -1;24064 -1;24086 -1;24119 -1;29962 -1;30182 -1;30\
    216 -1;30286 -1;34431 -1;34544 -1;34571 -1;34656 -1;29971 -1;30192 -1;30222 -1;30287 -1;34432 \
    -1;34545 -1;34572 -1;34657 -1;36433 -1;36546 -1;36570 -1;36658 -1;36700 -1;36735 -1;36748 -1;3\
    6768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08171 B09600.33;20400 B09600.70;20619 B09600.61;20646 B09600.69;20793 B09600.62;23939 B09\
      600.5;24064 B09600.6;24086 B09600.7;24119 B09600.8;29962 B09600.38;30182 B09600.39;3021\
      6 B09600.40;30286 B09600.41;34431 B09600.13;34544 B09600.14;34571 B09600.15;34656 B09600\
      .16;29971 B09600.54;30192 B09600.55;30222 B09600.56;30287 B09600.67;34432 B09600.21;3454\
      5 B09600.22;34572 B09600.23;34657 B09600.24;36433 B09600.46;36546 B09600.47;36570 B09600\
      .48;36658 B09600.49;36700 B09600.29;36735 B09600.30;36748 B09600.31;36768 B09600.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08168 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-622105) 33554432, degreeTerms% "08168 1;08170 -\
    1;25340 -1;25539 -1;25571 -1;25606 -1;29951 -1;30160 -1;30209 -1;30274 -1;29962 -1;30182 -1;30\
    216 -1;30286 -1;34431 -1;34544 -1;34571 -1;34656 -1;35481 -1;35552 -1;35568 -1;35623 -1;36425 \
    -1;36538 -1;36565 -1;36650 -1;36433 -1;36546 -1;36570 -1;36658 -1;36700 -1;36735 -1;36748 -1;3\
    6768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08170 B09600.33;25340 B09600.34;25539 B09600.35;25571 B09600.36;25606 B09600.37;29951 B09\
      600.9;30160 B09600.10;30209 B09600.11;30274 B09600.12;29962 B09600.38;30182 B09600.39;30\
      216 B09600.40;30286 B09600.41;34431 B09600.13;34544 B09600.14;34571 B09600.15;34656 B096\
      00.16;35481 B09600.42;35552 B09600.43;35568 B09600.44;35623 B09600.45;36425 B09600.25;36\
      538 B09600.26;36565 B09600.27;36650 B09600.28;36433 B09600.46;36546 B09600.47;36570 B096\
      00.48;36658 B09600.49;36700 B09600.29;36735 B09600.30;36748 B09600.31;36768 B09600.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08168 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-356739) 33554432, degreeTerms% "08168 1;08\
    169 -1;25349 -1;25550 -1;25577 -1;25608 -1;29953 -1;30162 -1;30211 -1;30276 -1;29971 -1;30\
    192 -1;30222 -1;30287 -1;34432 -1;34545 -1;34572 -1;34657 -1;35481 -1;35552 -1;35568 -1;35\
    623 -1;36425 -1;36538 -1;36565 -1;36650 -1;36433 -1;36546 -1;36570 -1;36658 -1;36700 -1;36\
    735 -1;36748 -1;36768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08169 B09600.33;25349 B09600.50;25550 B09600.51;25577 B09600.52;25608 B09600.64;29953 B09600.1\
    7;30162 B09600.18;30211 B09600.19;30276 B09600.20;29971 B09600.54;30192 B09600.55;30222 B09600\
    .56;30287 B09600.67;34432 B09600.21;34545 B09600.22;34572 B09600.23;34657 B09600.24;35481 B096\
    00.42;35552 B09600.43;35568 B09600.44;35623 B09600.45;36425 B09600.25;36538 B09600.26;36565 B0\
    9600.27;36650 B09600.28;36433 B09600.46;36546 B09600.47;36570 B09600.48;36658 B09600.49;36700 \
    B09600.29;36735 B09600.30;36748 B09600.31;36768 B09600.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08175 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-182187) 8388608, degreeTerms% "08175 1;08179 -\
    1;17429 -1;17643 -1;20612 -1;20787 -1;20621 -1;20794 -1;24065 -1;24120 -1;25552 -2;25609 -2;30\
    163 -2;30277 -2;30195 -2;30288 -2;34546 -2;34658 -2;35553 -1;35624 -1;36539 -1;36651 -1;36548 \
    -1;36659 -1;36736 -1;36769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08179 B09600.58;17429 B09600.59;17643 B09600.60;20612 B09600.2;20787 B09600.4;20621 B09600.61;\
    20794 B09600.62;24065 B09600.6;24120 B09600.8;25552 B09600.35;25609 B09600.63;30163 B09600.10;\
    30277 B09600.12;30195 B09600.39;30288 B09600.66;34546 B09600.14;34658 B09600.16;25552 B09600.5\
    1;25609 B09600.64;30163 B09600.18;30277 B09600.20;30195 B09600.55;30288 B09600.67;34546 B09600\
    .22;34658 B09600.24;35553 B09600.43;35624 B09600.45;36539 B09600.26;36651 B09600.28;36548 B096\
    00.47;36659 B09600.49;36736 B09600.30;36769 B09600.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-182187) 8388608, degreeTerms% "08175 1;08179 -\
    1;17429 -1;17643 -1;20612 -1;20787 -1;20621 -1;20794 -1;24065 -1;24120 -1;25552 -2;25609 -2;30\
    163 -2;30277 -2;30195 -2;30288 -2;34546 -2;34658 -2;35553 -1;35624 -1;36539 -1;36651 -1;36548 \
    -1;36659 -1;36736 -1;36769 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08175 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (309375) 67108864, degreeTerms% "08175 1;08178 -\
    1;20394 -1;20612 -2;20787 -1;23940 -1;24065 -2;24120 -1;29954 -2;30163 -4;30277 -2;34433 -2;34\
    546 -4;34658 -2;36426 -1;36539 -2;36651 -1;36701 -1;36736 -2;36769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08178 B09600.33;20394 B09600.1;20612 B09600.2;20612 B09600.3;20787 B09600.4;23940 B09600.5;240\
    65 B09600.6;24065 B09600.7;24120 B09600.8;29954 B09600.9;30163 B09600.10;30163 B09600.11;3027\
    7 B09600.12;34433 B09600.13;34546 B09600.14;34546 B09600.15;34658 B09600.16;29954 B09600.17;30\
    163 B09600.18;30163 B09600.19;30277 B09600.20;34433 B09600.21;34546 B09600.22;34546 B09600.23;\
    34658 B09600.24;36426 B09600.25;36539 B09600.26;36539 B09600.27;36651 B09600.28;36701 B09600.2\
    9;36736 B09600.30;36736 B09600.31;36769 B09600.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08175 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-204477) 33554432, degreeTerms% "08175 1;08177 \
    -1;20401 -1;20621 -2;20794 -1;23940 -1;24065 -2;24120 -1;29972 -2;30195 -4;30288 -2;34433 -2;3\
    4546 -4;34658 -2;36434 -1;36548 -2;36659 -1;36701 -1;36736 -2;36769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08177 B09600.33;20401 B09600.70;20621 B09600.61;20621 B09600.69;20794 B09600.62;23940 B09\
      600.5;24065 B09600.6;24065 B09600.7;24120 B09600.8;29972 B09600.38;30195 B09600.39;3019\
      5 B09600.40;30288 B09600.66;34433 B09600.13;34546 B09600.14;34546 B09600.15;34658 B09600\
      .16;29972 B09600.54;30195 B09600.55;30195 B09600.56;30288 B09600.67;34433 B09600.21;3454\
      6 B09600.22;34546 B09600.23;34658 B09600.24;36434 B09600.46;36548 B09600.47;36548 B09600\
      .48;36659 B09600.49;36701 B09600.29;36736 B09600.30;36736 B09600.31;36769 B09600.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08175 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (439581) 67108864, degreeTerms% "08175 1;08176 -\
    1;25350 -1;25552 -2;25609 -1;29954 -1;30163 -2;30277 -1;29972 -1;30195 -2;30288 -1;34433 -1;34\
    546 -2;34658 -1;35482 -1;35553 -2;35624 -1;36426 -1;36539 -2;36651 -1;36434 -1;36548 -2;36659 \
    -1;36701 -1;36736 -2;36769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08176 B09600.65;25350 B09600.34;25552 B09600.35;25552 B09600.36;25609 B09600.63;29954 B09\
      600.9;30163 B09600.10;30163 B09600.11;30277 B09600.12;29972 B09600.38;30195 B09600.39;30\
      195 B09600.40;30288 B09600.66;34433 B09600.13;34546 B09600.14;34546 B09600.15;34658 B096\
      00.16;35482 B09600.42;35553 B09600.43;35553 B09600.44;35624 B09600.45;36426 B09600.25;36\
      539 B09600.26;36539 B09600.27;36651 B09600.28;36434 B09600.46;36548 B09600.47;36548 B096\
      00.48;36659 B09600.49;36701 B09600.29;36736 B09600.30;36736 B09600.31;36769 B09600.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09632


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08175 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (439581) 67108864, degreeTerms% "08175 1;0817\
    6 -1;25350 -1;25552 -2;25609 -1;29954 -1;30163 -2;30277 -1;29972 -1;30195 -2;30288 -1;3443\
    3 -1;34546 -2;34658 -1;35482 -1;35553 -2;35624 -1;36426 -1;36539 -2;36651 -1;36434 -1;3654\
    8 -2;36659 -1;36701 -1;36736 -2;36769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08176 B09600.65;25350 B09600.34;25552 B09600.35;25552 B09600.36;25609 B09600.63;29954 B09\
      600.9;30163 B09600.10;30163 B09600.11;30277 B09600.12;29972 B09600.38;30195 B09600.39;30\
      195 B09600.40;30288 B09600.66;34433 B09600.13;34546 B09600.14;34546 B09600.15;34658 B096\
      00.16;35482 B09600.42;35553 B09600.43;35553 B09600.44;35624 B09600.45;36426 B09600.25;36\
      539 B09600.26;36539 B09600.27;36651 B09600.28;36434 B09600.46;36548 B09600.47;36548 B096\
      00.48;36659 B09600.49;36701 B09600.29;36736 B09600.30;36736 B09600.31;36769 B09600.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08180 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (123561) 33554432, degreeTerms% "08180 1;0818\
    3 -1;17430 -1;17644 -1;20613 -1;20788 -2;20620 -1;24066 -1;24121 -1;25553 -2;25611 -2;3016\
    5 -2;30280 -4;30193 -2;34547 -2;34659 -2;35554 -1;35625 -1;36540 -1;36652 -2;36547 -1;3673\
    7 -1;36770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08183 B09600.71;17430 B09600.59;17644 B09600.60;20613 B09600.2;20788 B09600.4;20620 B09600.61;\
    20788 B09600.72;24066 B09600.6;24121 B09600.8;25553 B09600.35;25611 B09600.63;30165 B09600.10;\
    30280 B09600.12;30193 B09600.39;30280 B09600.73;34547 B09600.14;34659 B09600.16;25553 B09600.5\
    1;25611 B09600.64;30165 B09600.18;30280 B09600.20;30193 B09600.55;30280 B09600.74;34547 B09600\
    .22;34659 B09600.24;35554 B09600.43;35625 B09600.45;36540 B09600.26;36652 B09600.28;36547 B096\
    00.47;36652 B09600.75;36737 B09600.30;36770 B09600.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08180 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (123561) 33554432, degreeTerms% "08180 1;0818\
    3 -1;17430 -1;17644 -1;20620 -1;20788 -2;20613 -1;24066 -1;24121 -1;25553 -2;25611 -2;3019\
    3 -2;30280 -4;30165 -2;34547 -2;34659 -2;35554 -1;35625 -1;36547 -1;36652 -2;36540 -1;3673\
    7 -1;36770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08183 B09600.71;17430 B09600.59;17644 B09600.60;20613 B09600.2;20788 B09600.4;20620 B09600.61;\
    20788 B09600.72;24066 B09600.6;24121 B09600.8;25553 B09600.35;25611 B09600.63;30165 B09600.10;\
    30280 B09600.12;30193 B09600.39;30280 B09600.73;34547 B09600.14;34659 B09600.16;25553 B09600.5\
    1;25611 B09600.64;30165 B09600.18;30280 B09600.20;30193 B09600.55;30280 B09600.74;34547 B09600\
    .22;34659 B09600.24;35554 B09600.43;35625 B09600.45;36540 B09600.26;36652 B09600.28;36547 B096\
    00.47;36652 B09600.75;36737 B09600.30;36770 B09600.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08180 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-67789) 67108864, degreeTerms% "08180 1;0818\
    2 -1;20395 -1;20613 -1;20620 -1;20788 -1;23941 -1;24066 -2;24121 -1;29956 -2;30165 -2;3019\
    3 -2;30280 -2;34434 -2;34547 -4;34659 -2;36427 -1;36540 -1;36547 -1;36652 -1;36702 -1;3673\
    7 -2;36770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08182 B09600.71;20395 B09600.1;20613 B09600.2;20620 B09600.3;20788 B09600.4;23941 B09600.5;240\
    66 B09600.6;24066 B09600.76;24121 B09600.8;29956 B09600.9;30165 B09600.10;30193 B09600.11;3028\
    0 B09600.12;34434 B09600.13;34547 B09600.14;34547 B09600.77;34659 B09600.16;29956 B09600.17;30\
    165 B09600.18;30193 B09600.19;30280 B09600.20;34434 B09600.21;34547 B09600.22;34547 B09600.78;\
    34659 B09600.24;36427 B09600.25;36540 B09600.26;36547 B09600.27;36652 B09600.28;36702 B09600.2\
    9;36737 B09600.30;36737 B09600.79;36770 B09600.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08180 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-67789) 67108864, degreeTerms% "08180 1;0818\
    2 -1;20395 -1;20620 -1;20613 -1;20788 -1;23941 -1;24066 -2;24121 -1;29956 -2;30193 -2;3016\
    5 -2;30280 -2;34434 -2;34547 -4;34659 -2;36427 -1;36547 -1;36540 -1;36652 -1;36702 -1;3673\
    7 -2;36770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08182 B09600.71;20395 B09600.1;20613 B09600.2;20620 B09600.3;20788 B09600.4;23941 B09600.5;240\
    66 B09600.6;24066 B09600.76;24121 B09600.8;29956 B09600.9;30165 B09600.10;30193 B09600.11;3028\
    0 B09600.12;34434 B09600.13;34547 B09600.14;34547 B09600.77;34659 B09600.16;29956 B09600.17;30\
    165 B09600.18;30193 B09600.19;30280 B09600.20;34434 B09600.21;34547 B09600.22;34547 B09600.78;\
    34659 B09600.24;36427 B09600.25;36540 B09600.26;36547 B09600.27;36652 B09600.28;36702 B09600.2\
    9;36737 B09600.30;36737 B09600.79;36770 B09600.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08180 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1875077) 33554432, degreeTerms% "08180 1;08181 \
    -1;25351 -1;25553 -2;25611 -1;29956 -2;30165 -2;30193 -2;30280 -2;34434 -1;34547 -2;34659 -1;3\
    5483 -1;35554 -2;35625 -1;36427 -2;36540 -2;36547 -2;36652 -2;36702 -1;36737 -2;36770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08181 B09600.65;25351 B09600.34;25553 B09600.35;25553 B09600.80;25611 B09600.63;29956 B09\
      600.9;30165 B09600.10;30193 B09600.11;30280 B09600.12;29956 B09600.81;30193 B09600.39;30\
      165 B09600.40;30280 B09600.73;34434 B09600.13;34547 B09600.14;34547 B09600.77;34659 B096\
      00.16;35483 B09600.42;35554 B09600.43;35554 B09600.82;35625 B09600.45;36427 B09600.25;36\
      540 B09600.26;36547 B09600.27;36652 B09600.28;36427 B09600.83;36547 B09600.47;36540 B096\
      00.48;36652 B09600.75;36702 B09600.29;36737 B09600.30;36737 B09600.79;36770 B09600.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1875077) 33554432, degreeTerms% "08180 1;08181 \
    -1;25351 -1;25553 -2;25611 -1;29956 -2;30165 -2;30193 -2;30280 -2;34434 -1;34547 -2;34659 -1;3\
    5483 -1;35554 -2;35625 -1;36427 -2;36540 -2;36547 -2;36652 -2;36702 -1;36737 -2;36770 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08184 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-617865) 67108864, degreeTerms% "08184 1;08190 -\
    1;17431 -1;17645 -1;20614 -1;20789 -1;20622 -1;20796 -1;24067 -1;24122 -1;25551 -1;25610 -1;30\
    164 -1;30279 -1;30194 -1;30289 -1;34548 -1;34660 -1;25554 -1;25612 -1;30166 -1;30281 -1;30196 \
    -1;30290 -1;34549 -1;34661 -1;35555 -1;35626 -1;36541 -1;36653 -1;36549 -1;36660 -1;36738 -1;3\
    6771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08190 B09600.33;17431 B09600.59;17645 B09600.60;20614 B09600.2;20789 B09600.4;20622 B09600.61;\
    20796 B09600.62;24067 B09600.6;24122 B09600.8;25551 B09600.35;25610 B09600.63;30164 B09600.10;\
    30279 B09600.12;30194 B09600.39;30289 B09600.66;34548 B09600.14;34660 B09600.16;25554 B09600.5\
    1;25612 B09600.64;30166 B09600.18;30281 B09600.20;30196 B09600.55;30290 B09600.67;34549 B09600\
    .22;34661 B09600.24;35555 B09600.43;35626 B09600.45;36541 B09600.26;36653 B09600.28;36549 B096\
    00.47;36660 B09600.49;36738 B09600.30;36771 B09600.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08184 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-486399) 67108864, degreeTerms% "08184 1;08189 -\
    1;17436 -1;17645 -1;20634 -1;20789 -1;20635 -1;20796 -1;24079 -1;24122 -1;25543 -1;25610 -1;30\
    184 -1;30279 -1;30186 -1;30289 -1;34556 -1;34660 -1;25566 -1;25612 -1;30201 -1;30281 -1;30203 \
    -1;30290 -1;34563 -1;34661 -1;35560 -1;35626 -1;36555 -1;36653 -1;36556 -1;36660 -1;36742 -1;3\
    6771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08189 B09600.33;17436 B09600.68;17645 B09600.60;20634 B09600.3;20789 B09600.4;20635 B09600.69;\
    20796 B09600.62;24079 B09600.7;24122 B09600.8;25543 B09600.36;25610 B09600.63;30184 B09600.11;\
    30279 B09600.12;30186 B09600.40;30289 B09600.66;34556 B09600.15;34660 B09600.16;25566 B09600.5\
    2;25612 B09600.64;30201 B09600.19;30281 B09600.20;30203 B09600.56;30290 B09600.67;34563 B09600\
    .23;34661 B09600.24;35560 B09600.44;35626 B09600.45;36555 B09600.27;36653 B09600.28;36556 B096\
    00.48;36660 B09600.49;36742 B09600.31;36771 B09600.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08184 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-148945) 16777216, degreeTerms% "08184 1;08188 -\
    1;20396 -1;20614 -1;20634 -1;20789 -1;23942 -1;24067 -1;24079 -1;24122 -1;29955 -1;30164 -1;30\
    184 -1;30279 -1;34435 -1;34548 -1;34556 -1;34660 -1;29957 -1;30166 -1;30201 -1;30281 -1;34436 \
    -1;34549 -1;34563 -1;34661 -1;36428 -1;36541 -1;36555 -1;36653 -1;36703 -1;36738 -1;36742 -1;3\
    6771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08188 B09600.33;20396 B09600.1;20614 B09600.2;20634 B09600.3;20789 B09600.4;23942 B09600.5;240\
    67 B09600.6;24079 B09600.7;24122 B09600.8;29955 B09600.9;30164 B09600.10;30184 B09600.11;3027\
    9 B09600.12;34435 B09600.13;34548 B09600.14;34556 B09600.15;34660 B09600.16;29957 B09600.17;30\
    166 B09600.18;30201 B09600.19;30281 B09600.20;34436 B09600.21;34549 B09600.22;34563 B09600.23;\
    34661 B09600.24;36428 B09600.25;36541 B09600.26;36555 B09600.27;36653 B09600.28;36703 B09600.2\
    9;36738 B09600.30;36742 B09600.31;36771 B09600.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08184 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1352207) 67108864, degreeTerms% "08184 1;0\
    8187 -1;20402 -1;20622 -1;20635 -1;20796 -1;23942 -1;24067 -1;24079 -1;24122 -1;29965 -1;3\
    0194 -1;30186 -1;30289 -1;34435 -1;34548 -1;34556 -1;34660 -1;29973 -1;30196 -1;30203 -1;3\
    0290 -1;34436 -1;34549 -1;34563 -1;34661 -1;36435 -1;36549 -1;36556 -1;36660 -1;36703 -1;3\
    6738 -1;36742 -1;36771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08187 B09600.33;20402 B09600.70;20622 B09600.61;20635 B09600.69;20796 B09600.62;23942 B09\
      600.5;24067 B09600.6;24079 B09600.7;24122 B09600.8;29965 B09600.81;30194 B09600.39;3018\
      6 B09600.40;30289 B09600.66;34435 B09600.13;34548 B09600.14;34556 B09600.15;34660 B09600\
      .16;29973 B09600.54;30196 B09600.55;30203 B09600.56;30290 B09600.67;34436 B09600.21;3454\
      9 B09600.22;34563 B09600.23;34661 B09600.24;36435 B09600.46;36549 B09600.47;36556 B09600\
      .48;36660 B09600.49;36703 B09600.29;36738 B09600.30;36742 B09600.31;36771 B09600.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08184 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2828199) 67108864, degreeTerms% "08184 1;0\
    8186 -1;25343 -1;25551 -1;25543 -1;25610 -1;29955 -1;30164 -1;30184 -1;30279 -1;29965 -1;3\
    0194 -1;30186 -1;30289 -1;34435 -1;34548 -1;34556 -1;34660 -1;35484 -1;35555 -1;35560 -1;3\
    5626 -1;36428 -1;36541 -1;36555 -1;36653 -1;36435 -1;36549 -1;36556 -1;36660 -1;36703 -1;3\
    6738 -1;36742 -1;36771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08186 B09600.33;25343 B09600.84;25551 B09600.35;25543 B09600.36;25610 B09600.63;29955 B09\
      600.9;30164 B09600.10;30184 B09600.11;30279 B09600.12;29965 B09600.81;30194 B09600.39;30\
      186 B09600.40;30289 B09600.66;34435 B09600.13;34548 B09600.14;34556 B09600.15;34660 B096\
      00.16;35484 B09600.42;35555 B09600.43;35560 B09600.44;35626 B09600.45;36428 B09600.25;36\
      541 B09600.26;36555 B09600.27;36653 B09600.28;36435 B09600.46;36549 B09600.47;36556 B096\
      00.48;36660 B09600.49;36703 B09600.29;36738 B09600.30;36742 B09600.31;36771 B09600.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08184 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1399875) 33554432, degreeTerms% "08184 1;0\
    8185 -1;25352 -1;25554 -1;25566 -1;25612 -1;29957 -1;30166 -1;30201 -1;30281 -1;29973 -1;3\
    0196 -1;30203 -1;30290 -1;34436 -1;34549 -1;34563 -1;34661 -1;35484 -1;35555 -1;35560 -1;3\
    5626 -1;36428 -1;36541 -1;36555 -1;36653 -1;36435 -1;36549 -1;36556 -1;36660 -1;36703 -1;3\
    6738 -1;36742 -1;36771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08185 B09600.33;25352 B09600.50;25554 B09600.51;25566 B09600.52;25612 B09600.64;29957 B09600.1\
    7;30166 B09600.18;30201 B09600.19;30281 B09600.20;29973 B09600.54;30196 B09600.55;30203 B09600\
    .56;30290 B09600.67;34436 B09600.21;34549 B09600.22;34563 B09600.23;34661 B09600.24;35484 B096\
    00.42;35555 B09600.43;35560 B09600.44;35626 B09600.45;36428 B09600.25;36541 B09600.26;36555 B0\
    9600.27;36653 B09600.28;36435 B09600.46;36549 B09600.47;36556 B09600.48;36660 B09600.49;36703 \
    B09600.29;36738 B09600.30;36742 B09600.31;36771 B09600.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08191 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1090621) 67108864, degreeTerms% "08191 1;0\
    8196 -1;17432 -1;17646 -1;20615 -1;20790 -1;20623 -1;20797 -1;24068 -1;24123 -1;25556 -2;2\
    5613 -2;30168 -2;30283 -2;30198 -2;30293 -2;34553 -2;34665 -2;35557 -1;35628 -1;36544 -1;3\
    6656 -1;36552 -1;36663 -1;36739 -1;36772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08196 B09600.33;17432 B09600.59;17646 B09600.60;20615 B09600.2;20790 B09600.4;20623 B09600.61;\
    20797 B09600.62;24068 B09600.6;24123 B09600.8;25556 B09600.35;25613 B09600.63;30168 B09600.10;\
    30283 B09600.12;30198 B09600.39;30293 B09600.66;34553 B09600.14;34665 B09600.16;25556 B09600.5\
    1;25613 B09600.64;30168 B09600.18;30283 B09600.20;30198 B09600.55;30293 B09600.67;34553 B09600\
    .22;34665 B09600.24;35557 B09600.43;35628 B09600.45;36544 B09600.26;36656 B09600.28;36552 B096\
    00.47;36663 B09600.49;36739 B09600.30;36772 B09600.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08191 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-638503) 33554432, degreeTerms% "08191 1;08195 \
    -1;17447 -1;17646 -1;20643 -1;20790 -1;20647 -1;20797 -1;24087 -1;24123 -1;25579 -2;25613 -2;3\
    0213 -2;30283 -2;30224 -2;30293 -2;34576 -2;34665 -2;35570 -1;35628 -1;36568 -1;36656 -1;3657\
    3 -1;36663 -1;36752 -1;36772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08195 B09600.33;17447 B09600.68;17646 B09600.60;20643 B09600.3;20790 B09600.4;20647 B09600.69;\
    20797 B09600.62;24087 B09600.7;24123 B09600.8;25579 B09600.36;25613 B09600.63;30213 B09600.11;\
    30283 B09600.12;30224 B09600.40;30293 B09600.66;34576 B09600.15;34665 B09600.16;25579 B09600.5\
    2;25613 B09600.64;30213 B09600.19;30283 B09600.20;30224 B09600.56;30293 B09600.67;34576 B09600\
    .23;34665 B09600.24;35570 B09600.44;35628 B09600.45;36568 B09600.27;36656 B09600.28;36573 B096\
    00.48;36663 B09600.49;36752 B09600.31;36772 B09600.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08191 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-163999) 8388608, degreeTerms% "08191 1;08194 -\
    1;20397 -1;20615 -1;20643 -1;20790 -1;23943 -1;24068 -1;24087 -1;24123 -1;29959 -2;30168 -2;30\
    213 -2;30283 -2;34440 -2;34553 -2;34576 -2;34665 -2;36431 -1;36544 -1;36568 -1;36656 -1;36707 \
    -1;36739 -1;36752 -1;36772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08194 B09600.33;20397 B09600.1;20615 B09600.2;20643 B09600.3;20790 B09600.4;23943 B09600.5;240\
    68 B09600.6;24087 B09600.7;24123 B09600.8;29959 B09600.9;30168 B09600.10;30213 B09600.11;3028\
    3 B09600.12;34440 B09600.13;34553 B09600.14;34576 B09600.15;34665 B09600.16;29959 B09600.17;30\
    168 B09600.18;30213 B09600.19;30283 B09600.20;34440 B09600.21;34553 B09600.22;34576 B09600.23;\
    34665 B09600.24;36431 B09600.25;36544 B09600.26;36568 B09600.27;36656 B09600.28;36707 B09600.2\
    9;36739 B09600.30;36752 B09600.31;36772 B09600.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09648


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08191 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-507569) 67108864, degreeTerms% "08191 1;08193 -\
    1;20403 -1;20623 -1;20647 -1;20797 -1;23943 -1;24068 -1;24087 -1;24123 -1;29975 -2;30198 -2;30\
    224 -2;30293 -2;34440 -2;34553 -2;34576 -2;34665 -2;36438 -1;36552 -1;36573 -1;36663 -1;36707 \
    -1;36739 -1;36752 -1;36772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08193 B09600.33;20403 B09600.70;20623 B09600.61;20647 B09600.69;20797 B09600.62;23943 B09\
      600.5;24068 B09600.6;24087 B09600.7;24123 B09600.8;29975 B09600.38;30198 B09600.39;3022\
      4 B09600.40;30293 B09600.66;34440 B09600.13;34553 B09600.14;34576 B09600.15;34665 B09600\
      .16;29975 B09600.54;30198 B09600.55;30224 B09600.56;30293 B09600.67;34440 B09600.21;3455\
      3 B09600.22;34576 B09600.23;34665 B09600.24;36438 B09600.46;36552 B09600.47;36573 B09600\
      .48;36663 B09600.49;36707 B09600.29;36739 B09600.30;36752 B09600.31;36772 B09600.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08191 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (80887) 67108864, degreeTerms% "08191 1;0819\
    2 -1;25354 -1;25556 -1;25579 -1;25613 -1;29959 -1;30168 -1;30213 -1;30283 -1;29975 -1;3019\
    8 -1;30224 -1;30293 -1;34440 -1;34553 -1;34576 -1;34665 -1;35486 -1;35557 -1;35570 -1;3562\
    8 -1;36431 -1;36544 -1;36568 -1;36656 -1;36438 -1;36552 -1;36573 -1;36663 -1;36707 -1;3673\
    9 -1;36752 -1;36772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08192 B09600.65;25354 B09600.34;25556 B09600.35;25579 B09600.36;25613 B09600.63;29959 B09\
      600.9;30168 B09600.10;30213 B09600.11;30283 B09600.12;29975 B09600.38;30198 B09600.39;30\
      224 B09600.40;30293 B09600.66;34440 B09600.13;34553 B09600.14;34576 B09600.15;34665 B096\
      00.16;35486 B09600.42;35557 B09600.43;35570 B09600.44;35628 B09600.45;36431 B09600.25;36\
      544 B09600.26;36568 B09600.27;36656 B09600.28;36438 B09600.46;36552 B09600.47;36573 B096\
      00.48;36663 B09600.49;36707 B09600.29;36739 B09600.30;36752 B09600.31;36772 B09600.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (80887) 67108864, degreeTerms% "08191 1;0819\
    2 -1;25354 -1;25556 -1;25579 -1;25613 -1;29959 -1;30168 -1;30213 -1;30283 -1;29975 -1;3019\
    8 -1;30224 -1;30293 -1;34440 -1;34553 -1;34576 -1;34665 -1;35486 -1;35557 -1;35570 -1;3562\
    8 -1;36431 -1;36544 -1;36568 -1;36656 -1;36438 -1;36552 -1;36573 -1;36663 -1;36707 -1;3673\
    9 -1;36752 -1;36772 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08197 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2068539) 67108864, degreeTerms% "08197 1;08202 \
    -1;17433 -1;17647 -1;20632 -2;20799 -2;24077 -1;24125 -1;25538 -1;25605 -1;30181 -2;30285 -2;3\
    4554 -1;34666 -1;25564 -1;25615 -1;30200 -2;30294 -2;34562 -1;34673 -1;35558 -1;35629 -1;3655\
    3 -2;36664 -2;36740 -1;36773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08202 B09600.33;17433 B09600.59;17647 B09600.60;20632 B09600.2;20799 B09600.4;20632 B09600.61;\
    20799 B09600.62;24077 B09600.6;24125 B09600.8;25538 B09600.35;25605 B09600.37;30181 B09600.10;\
    30285 B09600.12;30181 B09600.39;30285 B09600.41;34554 B09600.14;34666 B09600.16;25564 B09600.5\
    1;25615 B09600.53;30200 B09600.18;30294 B09600.20;30200 B09600.55;30294 B09600.57;34562 B09600\
    .22;34673 B09600.24;35558 B09600.43;35629 B09600.45;36553 B09600.26;36664 B09600.28;36553 B096\
    00.47;36664 B09600.49;36740 B09600.30;36773 B09600.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08197 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-577397) 16777216, degreeTerms% "08197 1;08201 -\
    1;17448 -1;17647 -1;20649 -2;20799 -2;24090 -1;24125 -1;25570 -1;25605 -1;30215 -2;30285 -2;34\
    577 -1;34666 -1;25580 -1;25615 -1;30226 -2;30294 -2;34582 -1;34673 -1;35571 -1;35629 -1;36574 \
    -2;36664 -2;36753 -1;36773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08201 B09600.33;17448 B09600.68;17647 B09600.60;20649 B09600.3;20799 B09600.4;20649 B09600.69;\
    20799 B09600.62;24090 B09600.7;24125 B09600.8;25570 B09600.36;25605 B09600.37;30215 B09600.11;\
    30285 B09600.12;30215 B09600.40;30285 B09600.41;34577 B09600.15;34666 B09600.16;25580 B09600.5\
    2;25615 B09600.53;30226 B09600.19;30294 B09600.20;30226 B09600.56;30294 B09600.57;34582 B09600\
    .23;34673 B09600.24;35571 B09600.44;35629 B09600.45;36574 B09600.27;36664 B09600.28;36574 B096\
    00.48;36664 B09600.49;36753 B09600.31;36773 B09600.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08197 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1628997) 67108864, degreeTerms% "08197 1;08\
    200 -1;20405 -1;20632 -1;20649 -1;20799 -1;23946 -1;24077 -1;24090 -1;24125 -1;29961 -1;30\
    181 -1;30215 -1;30285 -1;34441 -1;34554 -1;34577 -1;34666 -1;29977 -1;30200 -1;30226 -1;30\
    294 -1;34448 -1;34562 -1;34582 -1;34673 -1;36439 -1;36553 -1;36574 -1;36664 -1;36708 -1;36\
    740 -1;36753 -1;36773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08200 B09600.0;20405 B09600.1;20632 B09600.2;20649 B09600.3;20799 B09600.4;23946 B09600.5;2407\
    7 B09600.6;24090 B09600.7;24125 B09600.8;29961 B09600.9;30181 B09600.10;30215 B09600.11;30285 \
    B09600.12;34441 B09600.13;34554 B09600.14;34577 B09600.15;34666 B09600.16;29977 B09600.17;3020\
    0 B09600.18;30226 B09600.19;30294 B09600.20;34448 B09600.21;34562 B09600.22;34582 B09600.23;34\
    673 B09600.24;36439 B09600.25;36553 B09600.26;36574 B09600.27;36664 B09600.28;36708 B09600.29;\
    36740 B09600.30;36753 B09600.31;36773 B09600.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1628997) 67108864, degreeTerms% "08197 1;08\
    200 -1;20405 -1;20632 -1;20649 -1;20799 -1;23946 -1;24077 -1;24090 -1;24125 -1;29961 -1;30\
    181 -1;30215 -1;30285 -1;34441 -1;34554 -1;34577 -1;34666 -1;29977 -1;30200 -1;30226 -1;30\
    294 -1;34448 -1;34562 -1;34582 -1;34673 -1;36439 -1;36553 -1;36574 -1;36664 -1;36708 -1;36\
    740 -1;36753 -1;36773 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08197 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-223773) 8388608, degreeTerms% "08197 1;0819\
    9 -1;25339 -1;25538 -1;25570 -1;25605 -1;29961 -2;30181 -2;30215 -2;30285 -2;34441 -1;3455\
    4 -1;34577 -1;34666 -1;35487 -1;35558 -1;35571 -1;35629 -1;36439 -2;36553 -2;36574 -2;3666\
    4 -2;36708 -1;36740 -1;36753 -1;36773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08199 B09600.33;25339 B09600.34;25538 B09600.35;25570 B09600.36;25605 B09600.37;29961 B09\
      600.9;30181 B09600.10;30215 B09600.11;30285 B09600.12;29961 B09600.38;30181 B09600.39;30\
      215 B09600.40;30285 B09600.41;34441 B09600.13;34554 B09600.14;34577 B09600.15;34666 B096\
      00.16;35487 B09600.42;35558 B09600.43;35571 B09600.44;35629 B09600.45;36439 B09600.25;36\
      553 B09600.26;36574 B09600.27;36664 B09600.28;36439 B09600.46;36553 B09600.47;36574 B096\
      00.48;36664 B09600.49;36708 B09600.29;36740 B09600.30;36753 B09600.31;36773 B09600.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08197 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1796389) 67108864, degreeTerms% "08197 1;08198 \
    -1;25355 -1;25564 -1;25580 -1;25615 -1;29977 -2;30200 -2;30226 -2;30294 -2;34448 -1;34562 -1;3\
    4582 -1;34673 -1;35487 -1;35558 -1;35571 -1;35629 -1;36439 -2;36553 -2;36574 -2;36664 -2;3670\
    8 -1;36740 -1;36753 -1;36773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08198 B09600.33;25355 B09600.50;25564 B09600.51;25580 B09600.52;25615 B09600.53;29977 B09600.1\
    7;30200 B09600.18;30226 B09600.19;30294 B09600.20;29977 B09600.54;30200 B09600.55;30226 B09600\
    .56;30294 B09600.57;34448 B09600.21;34562 B09600.22;34582 B09600.23;34673 B09600.24;35487 B096\
    00.42;35558 B09600.43;35571 B09600.44;35629 B09600.45;36439 B09600.25;36553 B09600.26;36574 B0\
    9600.27;36664 B09600.28;36439 B09600.46;36553 B09600.47;36574 B09600.48;36664 B09600.49;36708 \
    B09600.29;36740 B09600.30;36753 B09600.31;36773 B09600.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08203 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2347585) 67108864, degreeTerms% "08203 1;08207 \
    -1;17434 -1;17648 -1;20633 -2;20800 -2;24078 -1;24126 -1;25541 -2;25608 -2;30183 -4;30287 -4;3\
    4555 -2;34667 -2;35559 -1;35630 -1;36554 -2;36665 -2;36741 -1;36774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08207 B09600.33;17434 B09600.59;17648 B09600.60;20633 B09600.2;20800 B09600.4;20633 B09600.61;\
    20800 B09600.62;24078 B09600.6;24126 B09600.8;25541 B09600.35;25608 B09600.37;30183 B09600.10;\
    30287 B09600.12;30183 B09600.39;30287 B09600.41;34555 B09600.14;34667 B09600.16;25541 B09600.5\
    1;25608 B09600.53;30183 B09600.18;30287 B09600.20;30183 B09600.55;30287 B09600.57;34555 B09600\
    .22;34667 B09600.24;35559 B09600.43;35630 B09600.45;36554 B09600.26;36665 B09600.28;36554 B096\
    00.47;36665 B09600.49;36741 B09600.30;36774 B09600.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08203 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1568777) 67108864, degreeTerms% "08203 1;0\
    8206 -1;17449 -1;17648 -1;20650 -2;20800 -2;24091 -1;24126 -1;25572 -2;25608 -2;30217 -4;3\
    0287 -4;34578 -2;34667 -2;35572 -1;35630 -1;36575 -2;36665 -2;36754 -1;36774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08206 B09600.33;17449 B09600.68;17648 B09600.60;20650 B09600.3;20800 B09600.4;20650 B09600.69;\
    20800 B09600.62;24091 B09600.7;24126 B09600.8;25572 B09600.36;25608 B09600.37;30217 B09600.11;\
    30287 B09600.12;30217 B09600.40;30287 B09600.41;34578 B09600.15;34667 B09600.16;25572 B09600.5\
    2;25608 B09600.53;30217 B09600.19;30287 B09600.20;30217 B09600.56;30287 B09600.57;34578 B09600\
    .23;34667 B09600.24;35572 B09600.44;35630 B09600.45;36575 B09600.27;36665 B09600.28;36575 B096\
    00.48;36665 B09600.49;36754 B09600.31;36774 B09600.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08203 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1793771) 67108864, degreeTerms% "08203 1;0\
    8205 -1;20406 -1;20633 -1;20650 -1;20800 -1;23947 -1;24078 -1;24091 -1;24126 -1;29963 -2;3\
    0183 -2;30217 -2;30287 -2;34442 -2;34555 -2;34578 -2;34667 -2;36440 -1;36554 -1;36575 -1;3\
    6665 -1;36709 -1;36741 -1;36754 -1;36774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08205 B09600.0;20406 B09600.1;20633 B09600.2;20650 B09600.3;20800 B09600.4;23947 B09600.5;2407\
    8 B09600.6;24091 B09600.7;24126 B09600.8;29963 B09600.9;30183 B09600.10;30217 B09600.11;30287 \
    B09600.12;34442 B09600.13;34555 B09600.14;34578 B09600.15;34667 B09600.16;29963 B09600.17;3018\
    3 B09600.18;30217 B09600.19;30287 B09600.20;34442 B09600.21;34555 B09600.22;34578 B09600.23;34\
    667 B09600.24;36440 B09600.25;36554 B09600.26;36575 B09600.27;36665 B09600.28;36709 B09600.29;\
    36741 B09600.30;36754 B09600.31;36774 B09600.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1793771) 67108864, degreeTerms% "08203 1;0\
    8205 -1;20406 -1;20633 -1;20650 -1;20800 -1;23947 -1;24078 -1;24091 -1;24126 -1;29963 -2;3\
    0183 -2;30217 -2;30287 -2;34442 -2;34555 -2;34578 -2;34667 -2;36440 -1;36554 -1;36575 -1;3\
    6665 -1;36709 -1;36741 -1;36754 -1;36774 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08203 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-663985) 67108864, degreeTerms% "08203 1;08204 \
    -1;25341 -1;25541 -1;25572 -1;25608 -1;29963 -2;30183 -2;30217 -2;30287 -2;34442 -1;34555 -1;3\
    4578 -1;34667 -1;35488 -1;35559 -1;35572 -1;35630 -1;36440 -2;36554 -2;36575 -2;36665 -2;3670\
    9 -1;36741 -1;36754 -1;36774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08204 B09600.65;25341 B09600.34;25541 B09600.35;25572 B09600.36;25608 B09600.37;29963 B09\
      600.9;30183 B09600.10;30217 B09600.11;30287 B09600.12;29963 B09600.38;30183 B09600.39;30\
      217 B09600.40;30287 B09600.41;34442 B09600.13;34555 B09600.14;34578 B09600.15;34667 B096\
      00.16;35488 B09600.42;35559 B09600.43;35572 B09600.44;35630 B09600.45;36440 B09600.25;36\
      554 B09600.26;36575 B09600.27;36665 B09600.28;36440 B09600.46;36554 B09600.47;36575 B096\
      00.48;36665 B09600.49;36709 B09600.29;36741 B09600.30;36754 B09600.31;36774 B09600.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-663985) 67108864, degreeTerms% "08203 1;08204 \
    -1;25341 -1;25541 -1;25572 -1;25608 -1;29963 -2;30183 -2;30217 -2;30287 -2;34442 -1;34555 -1;3\
    4578 -1;34667 -1;35488 -1;35559 -1;35572 -1;35630 -1;36440 -2;36554 -2;36575 -2;36665 -2;3670\
    9 -1;36741 -1;36754 -1;36774 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08208 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-748931) 67108864, degreeTerms% "08208 1;08212 \
    -1;17437 -1;17649 -1;20636 -2;20801 -2;24080 -1;24127 -1;25542 -1;25609 -1;30185 -2;30288 -2;3\
    4557 -1;34668 -1;25567 -1;25616 -1;30204 -2;30295 -2;34565 -1;34674 -1;35561 -1;35631 -1;3655\
    7 -2;36666 -2;36743 -1;36775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08212 B09600.58;17437 B09600.59;17649 B09600.60;20636 B09600.2;20801 B09600.4;20636 B09600.61;\
    20801 B09600.62;24080 B09600.6;24127 B09600.8;25542 B09600.35;25609 B09600.37;30185 B09600.10;\
    30288 B09600.12;30185 B09600.39;30288 B09600.41;34557 B09600.14;34668 B09600.16;25567 B09600.5\
    1;25616 B09600.53;30204 B09600.18;30295 B09600.20;30204 B09600.55;30295 B09600.57;34565 B09600\
    .22;34674 B09600.24;35561 B09600.43;35631 B09600.45;36557 B09600.26;36666 B09600.28;36557 B096\
    00.47;36666 B09600.49;36743 B09600.30;36775 B09600.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09648
end
end

/- ENReplay.Batches.Degree.B0151 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09664


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08208 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-748931) 67108864, degreeTerms% "08208 1;08212 -\
    1;17437 -1;17649 -1;20636 -2;20801 -2;24080 -1;24127 -1;25542 -1;25609 -1;30185 -2;30288 -2;34\
    557 -1;34668 -1;25567 -1;25616 -1;30204 -2;30295 -2;34565 -1;34674 -1;35561 -1;35631 -1;36557 \
    -2;36666 -2;36743 -1;36775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08212 B09600.58;17437 B09600.59;17649 B09600.60;20636 B09600.2;20801 B09600.4;20636 B09600.61;\
    20801 B09600.62;24080 B09600.6;24127 B09600.8;25542 B09600.35;25609 B09600.37;30185 B09600.10;\
    30288 B09600.12;30185 B09600.39;30288 B09600.41;34557 B09600.14;34668 B09600.16;25567 B09600.5\
    1;25616 B09600.53;30204 B09600.18;30295 B09600.20;30204 B09600.55;30295 B09600.57;34565 B09600\
    .22;34674 B09600.24;35561 B09600.43;35631 B09600.45;36557 B09600.26;36666 B09600.28;36557 B096\
    00.47;36666 B09600.49;36743 B09600.30;36775 B09600.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08208 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-970969) 67108864, degreeTerms% "08208 1;08211 -\
    1;20407 -1;20636 -2;20801 -1;23948 -1;24080 -2;24127 -1;29964 -1;30185 -2;30288 -1;34443 -1;34\
    557 -2;34668 -1;29978 -1;30204 -2;30295 -1;34449 -1;34565 -2;34674 -1;36441 -1;36557 -2;36666 \
    -1;36710 -1;36743 -2;36775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08211 B09600.0;20407 B09600.1;20636 B09600.2;20636 B09600.3;20801 B09600.4;23948 B09600.5;2408\
    0 B09600.6;24080 B09600.7;24127 B09600.8;29964 B09600.9;30185 B09600.10;30185 B09600.11;30288 \
    B09600.12;34443 B09600.13;34557 B09600.14;34557 B09600.15;34668 B09600.16;29978 B09600.17;3020\
    4 B09600.18;30204 B09600.19;30295 B09600.20;34449 B09600.21;34565 B09600.22;34565 B09600.23;34\
    674 B09600.24;36441 B09600.25;36557 B09600.26;36557 B09600.27;36666 B09600.28;36710 B09600.29;\
    36743 B09600.30;36743 B09600.31;36775 B09600.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-970969) 67108864, degreeTerms% "08208 1;08211 -\
    1;20407 -1;20636 -2;20801 -1;23948 -1;24080 -2;24127 -1;29964 -1;30185 -2;30288 -1;34443 -1;34\
    557 -2;34668 -1;29978 -1;30204 -2;30295 -1;34449 -1;34565 -2;34674 -1;36441 -1;36557 -2;36666 \
    -1;36710 -1;36743 -2;36775 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08208 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-662153) 67108864, degreeTerms% "08208 1;08210 -\
    1;25342 -1;25542 -2;25609 -1;29964 -2;30185 -4;30288 -2;34443 -1;34557 -2;34668 -1;35489 -1;35\
    561 -2;35631 -1;36441 -2;36557 -4;36666 -2;36710 -1;36743 -2;36775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08210 B09600.33;25342 B09600.34;25542 B09600.35;25542 B09600.36;25609 B09600.37;29964 B09\
      600.9;30185 B09600.10;30185 B09600.11;30288 B09600.12;29964 B09600.38;30185 B09600.39;30\
      185 B09600.40;30288 B09600.41;34443 B09600.13;34557 B09600.14;34557 B09600.15;34668 B096\
      00.16;35489 B09600.42;35561 B09600.43;35561 B09600.44;35631 B09600.45;36441 B09600.25;36\
      557 B09600.26;36557 B09600.27;36666 B09600.28;36441 B09600.46;36557 B09600.47;36557 B096\
      00.48;36666 B09600.49;36710 B09600.29;36743 B09600.30;36743 B09600.31;36775 B09600.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08208 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1433437) 67108864, degreeTerms% "08208 1;08209 \
    -1;25356 -1;25567 -2;25616 -1;29978 -2;30204 -4;30295 -2;34449 -1;34565 -2;34674 -1;35489 -1;3\
    5561 -2;35631 -1;36441 -2;36557 -4;36666 -2;36710 -1;36743 -2;36775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08209 B09600.33;25356 B09600.50;25567 B09600.51;25567 B09600.52;25616 B09600.53;29978 B09600.1\
    7;30204 B09600.18;30204 B09600.19;30295 B09600.20;29978 B09600.54;30204 B09600.55;30204 B09600\
    .56;30295 B09600.57;34449 B09600.21;34565 B09600.22;34565 B09600.23;34674 B09600.24;35489 B096\
    00.42;35561 B09600.43;35561 B09600.44;35631 B09600.45;36441 B09600.25;36557 B09600.26;36557 B0\
    9600.27;36666 B09600.28;36441 B09600.46;36557 B09600.47;36557 B09600.48;36666 B09600.49;36710 \
    B09600.29;36743 B09600.30;36743 B09600.31;36775 B09600.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08213 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-352631) 33554432, degreeTerms% "08213 1;08216 -\
    1;17438 -1;17650 -1;20637 -2;20802 -2;24081 -1;24128 -1;25544 -1;25612 -2;30187 -2;30290 -4;34\
    558 -1;34669 -2;25565 -1;30202 -2;34564 -1;35562 -1;35632 -1;36558 -2;36667 -2;36744 -1;36776 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08216 B09600.85;17438 B09600.59;17650 B09600.60;20637 B09600.2;20802 B09600.4;20637 B09600.61;\
    20802 B09600.62;24081 B09600.6;24128 B09600.8;25544 B09600.35;25612 B09600.37;30187 B09600.10;\
    30290 B09600.12;30187 B09600.39;30290 B09600.41;34558 B09600.14;34669 B09600.16;25565 B09600.5\
    1;25612 B09600.86;30202 B09600.18;30290 B09600.87;30202 B09600.55;30290 B09600.74;34564 B09600\
    .22;34669 B09600.88;35562 B09600.43;35632 B09600.45;36558 B09600.26;36667 B09600.28;36558 B096\
    00.47;36667 B09600.49;36744 B09600.30;36776 B09600.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08213 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-352631) 33554432, degreeTerms% "08213 1;08216 -\
    1;17438 -1;17650 -1;20637 -2;20802 -2;24081 -1;24128 -1;25565 -1;25612 -2;30202 -2;30290 -4;34\
    564 -1;34669 -2;25544 -1;30187 -2;34558 -1;35562 -1;35632 -1;36558 -2;36667 -2;36744 -1;36776 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08216 B09600.85;17438 B09600.59;17650 B09600.60;20637 B09600.2;20802 B09600.4;20637 B09600.61;\
    20802 B09600.62;24081 B09600.6;24128 B09600.8;25544 B09600.35;25612 B09600.37;30187 B09600.10;\
    30290 B09600.12;30187 B09600.39;30290 B09600.41;34558 B09600.14;34669 B09600.16;25565 B09600.5\
    1;25612 B09600.86;30202 B09600.18;30290 B09600.87;30202 B09600.55;30290 B09600.74;34564 B09600\
    .22;34669 B09600.88;35562 B09600.43;35632 B09600.45;36558 B09600.26;36667 B09600.28;36558 B096\
    00.47;36667 B09600.49;36744 B09600.30;36776 B09600.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08213 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-234185) 67108864, degreeTerms% "08213 1;08215 -\
    1;20408 -1;20637 -2;20802 -1;23949 -1;24081 -2;24128 -1;29966 -2;30187 -2;30202 -2;30290 -2;34\
    444 -2;34558 -2;34564 -2;34669 -2;36442 -1;36558 -2;36667 -1;36711 -1;36744 -2;36776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08215 B09600.0;20408 B09600.1;20637 B09600.2;20637 B09600.89;20802 B09600.4;23949 B09600.5;240\
    81 B09600.6;24081 B09600.90;24128 B09600.8;29966 B09600.9;30187 B09600.10;30202 B09600.11;3029\
    0 B09600.12;34444 B09600.13;34558 B09600.14;34564 B09600.15;34669 B09600.16;29966 B09600.91;30\
    202 B09600.18;30187 B09600.19;30290 B09600.87;34444 B09600.92;34564 B09600.22;34558 B09600.23;\
    34669 B09600.88;36442 B09600.25;36558 B09600.26;36558 B09600.93;36667 B09600.28;36711 B09600.2\
    9;36744 B09600.30;36744 B09600.94;36776 B09600.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-234185) 67108864, degreeTerms% "08213 1;08215 -\
    1;20408 -1;20637 -2;20802 -1;23949 -1;24081 -2;24128 -1;29966 -2;30187 -2;30202 -2;30290 -2;34\
    444 -2;34558 -2;34564 -2;34669 -2;36442 -1;36558 -2;36667 -1;36711 -1;36744 -2;36776 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08213 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-207929) 16777216, degreeTerms% "08213 1;08214 -\
    1;25344 -1;25544 -1;25565 -1;25612 -1;29966 -2;30187 -2;30202 -2;30290 -2;34444 -1;34558 -1;34\
    564 -1;34669 -1;35490 -1;35562 -2;35632 -1;36442 -2;36558 -4;36667 -2;36711 -1;36744 -2;36776 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08214 B09600.85;25344 B09600.34;25544 B09600.35;25565 B09600.36;25612 B09600.37;29966 B09\
      600.9;30187 B09600.10;30202 B09600.11;30290 B09600.12;29966 B09600.38;30187 B09600.39;30\
      202 B09600.40;30290 B09600.41;34444 B09600.13;34558 B09600.14;34564 B09600.15;34669 B096\
      00.16;35490 B09600.42;35562 B09600.43;35562 B09600.95;35632 B09600.45;36442 B09600.25;36\
      558 B09600.26;36558 B09600.93;36667 B09600.28;36442 B09600.46;36558 B09600.47;36558 B096\
      00.96;36667 B09600.49;36711 B09600.29;36744 B09600.30;36744 B09600.94;36776 B09600.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08213 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-207929) 16777216, degreeTerms% "08213 1;08214 \
    -1;25344 -1;25565 -1;25544 -1;25612 -1;29966 -2;30202 -2;30187 -2;30290 -2;34444 -1;34564 -1;3\
    4558 -1;34669 -1;35490 -1;35562 -2;35632 -1;36442 -2;36558 -4;36667 -2;36711 -1;36744 -2;3677\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08214 B09600.85;25344 B09600.34;25544 B09600.35;25565 B09600.36;25612 B09600.37;29966 B09\
      600.9;30187 B09600.10;30202 B09600.11;30290 B09600.12;29966 B09600.38;30187 B09600.39;30\
      202 B09600.40;30290 B09600.41;34444 B09600.13;34558 B09600.14;34564 B09600.15;34669 B096\
      00.16;35490 B09600.42;35562 B09600.43;35562 B09600.95;35632 B09600.45;36442 B09600.25;36\
      558 B09600.26;36558 B09600.93;36667 B09600.28;36442 B09600.46;36558 B09600.47;36558 B096\
      00.96;36667 B09600.49;36711 B09600.29;36744 B09600.30;36744 B09600.94;36776 B09600.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08217 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-370923) 33554432, degreeTerms% "08217 1;08222 \
    -1;17439 -1;17651 -1;20638 -2;20803 -2;24082 -1;24129 -1;25546 -1;25614 -1;30189 -2;30292 -2;3\
    4561 -1;34672 -1;25569 -1;25617 -1;30206 -2;30297 -2;34568 -1;34677 -1;35565 -1;35635 -1;3656\
    2 -2;36671 -2;36745 -1;36777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08222 B09600.33;17439 B09600.59;17651 B09600.60;20638 B09600.2;20803 B09600.4;20638 B09600.61;\
    20803 B09600.62;24082 B09600.6;24129 B09600.8;25546 B09600.35;25614 B09600.37;30189 B09600.10;\
    30292 B09600.12;30189 B09600.39;30292 B09600.41;34561 B09600.14;34672 B09600.16;25569 B09600.5\
    1;25617 B09600.64;30206 B09600.18;30297 B09600.20;30206 B09600.55;30297 B09600.57;34568 B09600\
    .22;34677 B09600.24;35565 B09600.43;35635 B09600.45;36562 B09600.26;36671 B09600.28;36562 B096\
    00.47;36671 B09600.49;36745 B09600.30;36777 B09600.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08217 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-972241) 67108864, degreeTerms% "08217 1;08221 \
    -1;17450 -1;17651 -1;20651 -2;20803 -2;24092 -1;24129 -1;25574 -1;25614 -1;30219 -2;30292 -2;3\
    4581 -1;34672 -1;25582 -1;25617 -1;30228 -2;30297 -2;34585 -1;34677 -1;35575 -1;35635 -1;3657\
    9 -2;36671 -2;36757 -1;36777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08221 B09600.33;17450 B09600.68;17651 B09600.60;20651 B09600.3;20803 B09600.4;20651 B09600.69;\
    20803 B09600.62;24092 B09600.7;24129 B09600.8;25574 B09600.36;25614 B09600.37;30219 B09600.11;\
    30292 B09600.12;30219 B09600.40;30292 B09600.41;34581 B09600.15;34672 B09600.16;25582 B09600.5\
    2;25617 B09600.64;30228 B09600.19;30297 B09600.20;30228 B09600.56;30297 B09600.57;34585 B09600\
    .23;34677 B09600.24;35575 B09600.44;35635 B09600.45;36579 B09600.27;36671 B09600.28;36579 B096\
    00.48;36671 B09600.49;36757 B09600.31;36777 B09600.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08217 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-9217) 33554432, degreeTerms% "08217 1;0822\
    0 -1;20409 -1;20638 -1;20651 -1;20803 -1;23950 -1;24082 -1;24092 -1;24129 -1;29968 -1;3018\
    9 -1;30219 -1;30292 -1;34447 -1;34561 -1;34581 -1;34672 -1;29980 -1;30206 -1;30228 -1;3029\
    7 -1;34452 -1;34568 -1;34585 -1;34677 -1;36446 -1;36562 -1;36579 -1;36671 -1;36715 -1;3674\
    5 -1;36757 -1;36777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08220 B09600.0;20409 B09600.1;20638 B09600.2;20651 B09600.3;20803 B09600.4;23950 B09600.5;2408\
    2 B09600.6;24092 B09600.7;24129 B09600.8;29968 B09600.9;30189 B09600.10;30219 B09600.11;30292 \
    B09600.12;34447 B09600.13;34561 B09600.14;34581 B09600.15;34672 B09600.16;29980 B09600.17;3020\
    6 B09600.18;30228 B09600.19;30297 B09600.20;34452 B09600.21;34568 B09600.22;34585 B09600.23;34\
    677 B09600.24;36446 B09600.25;36562 B09600.26;36579 B09600.27;36671 B09600.28;36715 B09600.29;\
    36745 B09600.30;36757 B09600.31;36777 B09600.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-9217) 33554432, degreeTerms% "08217 1;0822\
    0 -1;20409 -1;20638 -1;20651 -1;20803 -1;23950 -1;24082 -1;24092 -1;24129 -1;29968 -1;3018\
    9 -1;30219 -1;30292 -1;34447 -1;34561 -1;34581 -1;34672 -1;29980 -1;30206 -1;30228 -1;3029\
    7 -1;34452 -1;34568 -1;34585 -1;34677 -1;36446 -1;36562 -1;36579 -1;36671 -1;36715 -1;3674\
    5 -1;36757 -1;36777 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08217 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-339989) 67108864, degreeTerms% "08217 1;08219 \
    -1;25346 -1;25546 -1;25574 -1;25614 -1;29968 -2;30189 -2;30219 -2;30292 -2;34447 -1;34561 -1;3\
    4581 -1;34672 -1;35493 -1;35565 -1;35575 -1;35635 -1;36446 -2;36562 -2;36579 -2;36671 -2;3671\
    5 -1;36745 -1;36757 -1;36777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08219 B09600.33;25346 B09600.34;25546 B09600.35;25574 B09600.36;25614 B09600.37;29968 B09\
      600.9;30189 B09600.10;30219 B09600.11;30292 B09600.12;29968 B09600.38;30189 B09600.39;30\
      219 B09600.40;30292 B09600.41;34447 B09600.13;34561 B09600.14;34581 B09600.15;34672 B096\
      00.16;35493 B09600.42;35565 B09600.43;35575 B09600.44;35635 B09600.45;36446 B09600.25;36\
      562 B09600.26;36579 B09600.27;36671 B09600.28;36446 B09600.46;36562 B09600.47;36579 B096\
      00.48;36671 B09600.49;36715 B09600.29;36745 B09600.30;36757 B09600.31;36777 B09600.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09680


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08217 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-368067) 67108864, degreeTerms% "08217 1;08218 -\
    1;25358 -1;25569 -1;25582 -1;25617 -1;29980 -2;30206 -2;30228 -2;30297 -2;34452 -1;34568 -1;34\
    585 -1;34677 -1;35493 -1;35565 -1;35575 -1;35635 -1;36446 -2;36562 -2;36579 -2;36671 -2;36715 \
    -1;36745 -1;36757 -1;36777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08218 B09600.33;25358 B09600.50;25569 B09600.51;25582 B09600.52;25617 B09600.64;29980 B09600.1\
    7;30206 B09600.18;30228 B09600.19;30297 B09600.20;29980 B09600.54;30206 B09600.55;30228 B09600\
    .56;30297 B09600.57;34452 B09600.21;34568 B09600.22;34585 B09600.23;34677 B09600.24;35493 B096\
    00.42;35565 B09600.43;35575 B09600.44;35635 B09600.45;36446 B09600.25;36562 B09600.26;36579 B0\
    9600.27;36671 B09600.28;36446 B09600.46;36562 B09600.47;36579 B09600.48;36671 B09600.49;36715 \
    B09600.29;36745 B09600.30;36757 B09600.31;36777 B09600.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08223 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-446443) 67108864, degreeTerms% "08223 1;08226 -\
    1;17451 -1;17652 -1;20653 -2;20804 -2;24094 -1;24130 -1;25585 -2;25618 -2;30233 -4;30300 -4;34\
    592 -2;34684 -2;35579 -1;35639 -1;36586 -2;36678 -2;36758 -1;36778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08226 B09600.58;17451 B09600.59;17652 B09600.60;20653 B09600.2;20804 B09600.4;20653 B09600.61;\
    20804 B09600.62;24094 B09600.6;24130 B09600.8;25585 B09600.35;25618 B09600.63;30233 B09600.10;\
    30300 B09600.12;30233 B09600.39;30300 B09600.41;34592 B09600.14;34684 B09600.16;25585 B09600.5\
    1;25618 B09600.64;30233 B09600.18;30300 B09600.20;30233 B09600.55;30300 B09600.57;34592 B09600\
    .22;34684 B09600.24;35579 B09600.43;35639 B09600.45;36586 B09600.26;36678 B09600.28;36586 B096\
    00.47;36678 B09600.49;36758 B09600.30;36778 B09600.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-446443) 67108864, degreeTerms% "08223 1;08226 -\
    1;17451 -1;17652 -1;20653 -2;20804 -2;24094 -1;24130 -1;25585 -2;25618 -2;30233 -4;30300 -4;34\
    592 -2;34684 -2;35579 -1;35639 -1;36586 -2;36678 -2;36758 -1;36778 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08223 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1160627) 67108864, degreeTerms% "08223 1;08225 \
    -1;20411 -1;20653 -2;20804 -1;23952 -1;24094 -2;24130 -1;29985 -2;30233 -4;30300 -2;34459 -2;3\
    4592 -4;34684 -2;36453 -1;36586 -2;36678 -1;36723 -1;36758 -2;36778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08225 B09600.0;20411 B09600.1;20653 B09600.2;20653 B09600.3;20804 B09600.4;23952 B09600.5;2409\
    4 B09600.6;24094 B09600.7;24130 B09600.8;29985 B09600.9;30233 B09600.10;30233 B09600.11;30300 \
    B09600.12;34459 B09600.13;34592 B09600.14;34592 B09600.15;34684 B09600.16;29985 B09600.17;3023\
    3 B09600.18;30233 B09600.19;30300 B09600.20;34459 B09600.21;34592 B09600.22;34592 B09600.23;34\
    684 B09600.24;36453 B09600.25;36586 B09600.26;36586 B09600.27;36678 B09600.28;36723 B09600.29;\
    36758 B09600.30;36758 B09600.31;36778 B09600.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1160627) 67108864, degreeTerms% "08223 1;08225 \
    -1;20411 -1;20653 -2;20804 -1;23952 -1;24094 -2;24130 -1;29985 -2;30233 -4;30300 -2;34459 -2;3\
    4592 -4;34684 -2;36453 -1;36586 -2;36678 -1;36723 -1;36758 -2;36778 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08223 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-141429) 33554432, degreeTerms% "08223 1;08224 -\
    1;25361 -1;25585 -2;25618 -1;29985 -2;30233 -4;30300 -2;34459 -1;34592 -2;34684 -1;35497 -1;35\
    579 -2;35639 -1;36453 -2;36586 -4;36678 -2;36723 -1;36758 -2;36778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08224 B09600.65;25361 B09600.34;25585 B09600.35;25585 B09600.36;25618 B09600.63;29985 B09\
      600.9;30233 B09600.10;30233 B09600.11;30300 B09600.12;29985 B09600.38;30233 B09600.39;30\
      233 B09600.40;30300 B09600.41;34459 B09600.13;34592 B09600.14;34592 B09600.15;34684 B096\
      00.16;35497 B09600.42;35579 B09600.43;35579 B09600.44;35639 B09600.45;36453 B09600.25;36\
      586 B09600.26;36586 B09600.27;36678 B09600.28;36453 B09600.46;36586 B09600.47;36586 B096\
      00.48;36678 B09600.49;36723 B09600.29;36758 B09600.30;36758 B09600.31;36778 B09600.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-141429) 33554432, degreeTerms% "08223 1;08224 -\
    1;25361 -1;25585 -2;25618 -1;29985 -2;30233 -4;30300 -2;34459 -1;34592 -2;34684 -1;35497 -1;35\
    579 -2;35639 -1;36453 -2;36586 -4;36678 -2;36723 -1;36758 -2;36778 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02718 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (13403) 33554432, degreeTerms% "02718 1;02719 -1;\
    08233 -1;09804 -1;10357 -1;11079 -1;09986 -1;13058 -1;13521 -1;13897 -1;10378 -1;13602 -1;1465\
    2 -1;14782 -1;11247 -1;14040 -1;14870 -1;15103 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02719 B09600.97;08233 B09600.98;09804 B09600.99;09986 B09600.100;13058 B09600.101;10357 B09600\
    .102;11079 B09600.103;13521 B09600.104;13897 B09600.105;10378 B09600.106;13602 B09600.107;1124\
    7 B09600.108;14040 B09600.109;14652 B09600.110;14782 B09600.111;14870 B09600.112;15103 B09600.\
    113"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02718 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (11193) 524288, degreeTerms% "02718 1;02733 -1;05\
    583 -1;09804 -1;07751 -1;11079 -1;07680 -1;13058 -1;10580 -1;13897 -1;09668 -1;13602 -1;12930 \
    -1;14782 -1;10685 -1;14040 -1;13770 -1;15103 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02733 B09600.97;05583 B09600.114;07680 B09600.115;07751 B09600.116;10580 B09600.117;09668 B096\
    00.118;10685 B09600.119;12930 B09600.120;13770 B09600.121;09804 B09600.99;13058 B09600.101;110\
    79 B09600.103;13897 B09600.105;13602 B09600.107;14040 B09600.109;14782 B09600.111;15103 B09600\
    .113"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02718 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (128713) 33554432, degreeTerms% "02718 1;0272\
    4 -1;06364 -1;10357 -1;07751 -1;11079 -1;09733 -1;13521 -1;10580 -1;13897 -1;12567 -1;1465\
    2 -1;12930 -1;14782 -1;12986 -1;14870 -1;13770 -1;15103 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02724 B09600.97;06364 B09600.122;07751 B09600.116;09733 B09600.123;10580 B09600.117;12567 B096\
    00.124;12930 B09600.120;12986 B09600.125;13770 B09600.121;10357 B09600.102;11079 B09600.103;13\
    521 B09600.104;13897 B09600.105;14652 B09600.110;14782 B09600.111;14870 B09600.112;15103 B0960\
    0.113"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02718 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-18719) 16777216, degreeTerms% "02718 1;02728 -\
    1;05667 -1;09986 -1;07680 -1;13058 -1;09733 -1;13521 -1;10580 -1;13897 -1;07863 -1;11247 -1;10\
    685 -1;14040 -1;12986 -1;14870 -1;13770 -1;15103 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02728 B09600.97;05667 B09600.126;07680 B09600.115;09733 B09600.123;10580 B09600.117;07863 B096\
    00.127;10685 B09600.119;12986 B09600.125;13770 B09600.121;09986 B09600.100;13058 B09600.101;13\
    521 B09600.104;13897 B09600.105;11247 B09600.108;14040 B09600.109;14870 B09600.112;15103 B0960\
    0.113"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02718 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-242291) 8388608, degreeTerms% "02718 1;02721 -\
    1;06399 -1;10378 -1;09668 -1;13602 -1;12567 -1;14652 -1;12930 -1;14782 -1;07863 -1;11247 -1;10\
    685 -1;14040 -1;12986 -1;14870 -1;13770 -1;15103 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02721 B09600.97;06399 B09600.128;09668 B09600.118;07863 B09600.127;10685 B09600.119;12567 B096\
    00.124;12930 B09600.120;12986 B09600.125;13770 B09600.121;10378 B09600.106;13602 B09600.107;11\
    247 B09600.108;14040 B09600.109;14652 B09600.110;14782 B09600.111;14870 B09600.112;15103 B0960\
    0.113"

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
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (821171) 67108864, degreeTerms% "08227 1;08233 -\
    1;17679 -1;19053 -1;19098 -1;20823 -1;19062 -1;26027 -1;26171 -1;30324 -1;19107 -1;26161 -1;26\
    282 -1;30519 -1;20830 -1;30332 -1;30540 -1;36825 -1;32057 -1;32210 -1;32614 -1;33161 -1;32262 \
    -1;37015 -1;37061 -1;37177 -1;32639 -1;37071 -1;37230 -1;37366 -1;33224 -1;37184 -1;37373 -1;3\
    7477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08233 B09600.129;17679 B09600.130;19053 B09600.131;19098 B09600.132;20823 B09600.133;19062 B09\
    600.134;26027 B09600.135;26171 B09600.136;30324 B09600.137;19107 B09600.138;26161 B09600.139;2\
    6282 B09600.140;30519 B09600.141;20830 B09600.142;30332 B09600.143;30540 B09600.144;36825 B096\
    00.145;32057 B09600.146;32210 B09600.147;32614 B09600.148;33161 B09600.149;32262 B09600.150;37\
    015 B09600.151;37061 B09600.152;37177 B09600.153;32639 B09600.154;37071 B09600.155;37230 B0960\
    0.156;37366 B09600.157;33224 B09600.158;37184 B09600.159;37373 B09600.160;37477 B09600.161"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-393817) 33554432, degreeTerms% "08227 1;08\
    232 -1;18083 -1;19053 -1;20033 -1;20823 -1;24654 -1;26027 -1;28135 -1;30324 -1;25738 -1;26\
    161 -1;30417 -1;30519 -1;28184 -1;30332 -1;36779 -1;36825 -1;27610 -1;32210 -1;29699 -1;33\
    161 -1;34916 -1;37015 -1;37097 -1;37177 -1;37043 -1;37071 -1;37288 -1;37366 -1;37121 -1;37\
    184 -1;37422 -1;37477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08232 B09600.129;18083 B09600.162;19053 B09600.131;20033 B09600.163;20823 B09600.133;24654 B09\
    600.164;26027 B09600.135;28135 B09600.165;30324 B09600.137;25738 B09600.166;26161 B09600.139;3\
    0417 B09600.167;30519 B09600.141;28184 B09600.168;30332 B09600.143;36779 B09600.169;36825 B096\
    00.145;27610 B09600.170;32210 B09600.147;29699 B09600.171;33161 B09600.149;34916 B09600.172;37\
    015 B09600.151;37097 B09600.173;37177 B09600.153;37043 B09600.174;37071 B09600.155;37288 B0960\
    0.175;37366 B09600.157;37121 B09600.176;37184 B09600.159;37422 B09600.177;37477 B09600.161"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-301553) 33554432, degreeTerms% "08227 1;08\
    231 -1;18452 -1;19098 -1;20033 -1;20823 -1;25747 -1;26171 -1;28135 -1;30324 -1;25838 -1;26\
    282 -1;30417 -1;30519 -1;30425 -1;30540 -1;36779 -1;36825 -1;28457 -1;32614 -1;29699 -1;33\
    161 -1;37037 -1;37061 -1;37097 -1;37177 -1;37205 -1;37230 -1;37288 -1;37366 -1;37295 -1;37\
    373 -1;37422 -1;37477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08231 B09600.129;18452 B09600.178;19098 B09600.132;20033 B09600.163;20823 B09600.133;25747 B09\
    600.179;26171 B09600.136;28135 B09600.165;30324 B09600.137;25838 B09600.180;26282 B09600.140;3\
    0417 B09600.167;30519 B09600.141;30425 B09600.181;30540 B09600.144;36779 B09600.169;36825 B096\
    00.145;28457 B09600.182;32614 B09600.148;29699 B09600.171;33161 B09600.149;37037 B09600.183;37\
    061 B09600.152;37097 B09600.173;37177 B09600.153;37205 B09600.184;37230 B09600.156;37288 B0960\
    0.175;37366 B09600.157;37295 B09600.185;37373 B09600.160;37422 B09600.177;37477 B09600.161"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1017501) 67108864, degreeTerms% "08227 1;0\
    8230 -1;18109 -1;19062 -1;24654 -1;26027 -1;25747 -1;26171 -1;28135 -1;30324 -1;20061 -1;2\
    0830 -1;28184 -1;30332 -1;30425 -1;30540 -1;36779 -1;36825 -1;27634 -1;32262 -1;34916 -1;3\
    7015 -1;37037 -1;37061 -1;37097 -1;37177 -1;29751 -1;33224 -1;37121 -1;37184 -1;37295 -1;3\
    7373 -1;37422 -1;37477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08230 B09600.129;18109 B09600.186;19062 B09600.134;24654 B09600.164;26027 B09600.135;25747 B09\
    600.179;26171 B09600.136;28135 B09600.165;30324 B09600.137;20061 B09600.187;20830 B09600.142;2\
    8184 B09600.168;30332 B09600.143;30425 B09600.181;30540 B09600.144;36779 B09600.169;36825 B096\
    00.145;27634 B09600.188;32262 B09600.150;34916 B09600.172;37015 B09600.151;37037 B09600.183;37\
    061 B09600.152;37097 B09600.173;37177 B09600.153;29751 B09600.189;33224 B09600.158;37121 B0960\
    0.176;37184 B09600.159;37295 B09600.185;37373 B09600.160;37422 B09600.177;37477 B09600.161"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09696


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-439483) 67108864, degreeTerms% "08227 1;08229 -\
    1;18457 -1;19107 -1;25738 -1;26161 -1;25838 -1;26282 -1;30417 -1;30519 -1;20061 -1;20830 -1;28\
    184 -1;30332 -1;30425 -1;30540 -1;36779 -1;36825 -1;28477 -1;32639 -1;37043 -1;37071 -1;37205 \
    -1;37230 -1;37288 -1;37366 -1;29751 -1;33224 -1;37121 -1;37184 -1;37295 -1;37373 -1;37422 -1;3\
    7477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08229 B09600.129;18457 B09600.190;19107 B09600.138;25738 B09600.166;26161 B09600.139;25838 B09\
    600.180;26282 B09600.140;30417 B09600.167;30519 B09600.141;20061 B09600.187;20830 B09600.142;2\
    8184 B09600.168;30332 B09600.143;30425 B09600.181;30540 B09600.144;36779 B09600.169;36825 B096\
    00.145;28477 B09600.191;32639 B09600.154;37043 B09600.174;37071 B09600.155;37205 B09600.184;37\
    230 B09600.156;37288 B09600.175;37366 B09600.157;29751 B09600.189;33224 B09600.158;37121 B0960\
    0.176;37184 B09600.159;37295 B09600.185;37373 B09600.160;37422 B09600.177;37477 B09600.161"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2542081) 67108864, degreeTerms% "08227 1;08\
    228 -1;25978 -1;32057 -1;27610 -1;32210 -1;28457 -1;32614 -1;29699 -1;33161 -1;27634 -1;32\
    262 -1;34916 -1;37015 -1;37037 -1;37061 -1;37097 -1;37177 -1;28477 -1;32639 -1;37043 -1;37\
    071 -1;37205 -1;37230 -1;37288 -1;37366 -1;29751 -1;33224 -1;37121 -1;37184 -1;37295 -1;37\
    373 -1;37422 -1;37477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08228 B09600.129;25978 B09600.192;32057 B09600.146;27610 B09600.170;32210 B09600.147;28457 B09\
    600.182;32614 B09600.148;29699 B09600.171;33161 B09600.149;27634 B09600.188;32262 B09600.150;3\
    4916 B09600.172;37015 B09600.151;37037 B09600.183;37061 B09600.152;37097 B09600.173;37177 B096\
    00.153;28477 B09600.191;32639 B09600.154;37043 B09600.174;37071 B09600.155;37205 B09600.184;37\
    230 B09600.156;37288 B09600.175;37366 B09600.157;29751 B09600.189;33224 B09600.158;37121 B0960\
    0.176;37184 B09600.159;37295 B09600.185;37373 B09600.160;37422 B09600.177;37477 B09600.161"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02739 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2917073) 67108864, degreeTerms% "02739 1;02740 \
    -1;08238 -1;09832 -2;10364 -2;11112 -2;13092 -1;13554 -2;13928 -2;14658 -1;14821 -2;15110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02740 B09600.97;08238 B09600.98;09832 B09600.99;09832 B09600.100;13092 B09600.101;10364 B09600\
    .193;11112 B09600.103;13554 B09600.104;13928 B09600.105;10364 B09600.106;13554 B09600.194;1111\
    2 B09600.108;13928 B09600.109;14658 B09600.195;14821 B09600.111;14821 B09600.196;15110 B09600.\
    113"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02739 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-251983) 33554432, degreeTerms% "02739 1;02746 -\
    1;05604 -1;09832 -1;07777 -1;11112 -1;07693 -1;13092 -1;10601 -2;13928 -2;09701 -1;13554 -1;12\
    942 -1;14821 -1;13777 -1;15110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02746 B09600.197;05604 B09600.114;07693 B09600.115;07777 B09600.116;10601 B09600.117;09701 B09\
    600.118;10601 B09600.119;12942 B09600.120;13777 B09600.121;09832 B09600.99;13092 B09600.101;11\
    112 B09600.103;13928 B09600.105;13554 B09600.194;13928 B09600.109;14821 B09600.111;15110 B0960\
    0.113"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02739 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2091225) 67108864, degreeTerms% "02739 1;02742 \
    -1;06378 -1;10364 -1;07777 -1;11112 -1;09701 -1;13554 -1;10601 -1;13928 -1;12574 -1;14658 -1;1\
    2942 -2;14821 -2;13777 -1;15110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02742 B09600.197;06378 B09600.122;07777 B09600.116;09701 B09600.198;10601 B09600.117;12574 B09\
    600.124;12942 B09600.120;12942 B09600.125;13777 B09600.121;10364 B09600.193;11112 B09600.103;1\
    3554 B09600.104;13928 B09600.105;14658 B09600.195;14821 B09600.111;14821 B09600.196;15110 B096\
    00.113"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02739 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-251983) 33554432, degreeTerms% "02739 1;02746 -\
    1;05604 -1;09832 -1;07693 -1;13092 -1;09701 -1;13554 -1;10601 -2;13928 -2;07777 -1;11112 -1;12\
    942 -1;14821 -1;13777 -1;15110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02746 B09600.197;05604 B09600.114;07693 B09600.115;07777 B09600.116;10601 B09600.117;09701 B09\
    600.118;10601 B09600.119;12942 B09600.120;13777 B09600.121;09832 B09600.99;13092 B09600.101;11\
    112 B09600.103;13928 B09600.105;13554 B09600.194;13928 B09600.109;14821 B09600.111;15110 B0960\
    0.113"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02739 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2091225) 67108864, degreeTerms% "02739 1;02742 \
    -1;06378 -1;10364 -1;09701 -1;13554 -1;12574 -1;14658 -1;12942 -2;14821 -2;07777 -1;11112 -1;1\
    0601 -1;13928 -1;13777 -1;15110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02742 B09600.197;06378 B09600.122;07777 B09600.116;09701 B09600.198;10601 B09600.117;12574 B09\
    600.124;12942 B09600.120;12942 B09600.125;13777 B09600.121;10364 B09600.193;11112 B09600.103;1\
    3554 B09600.104;13928 B09600.105;14658 B09600.195;14821 B09600.111;14821 B09600.196;15110 B096\
    00.113"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-248215) 33554432, degreeTerms% "08234 1;08238 -\
    1;17680 -1;19054 -2;19099 -2;20824 -2;26028 -1;26162 -2;30325 -2;26283 -1;30521 -2;36826 -1;32\
    063 -1;32218 -2;32619 -2;33170 -2;37016 -1;37062 -2;37178 -2;37231 -1;37367 -2;37478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08238 B09600.199;17680 B09600.130;19054 B09600.131;19099 B09600.132;20824 B09600.133;19054 B09\
    600.134;26028 B09600.135;26162 B09600.136;30325 B09600.137;19099 B09600.138;26162 B09600.139;2\
    6283 B09600.140;30521 B09600.141;20824 B09600.142;30325 B09600.143;30521 B09600.144;36826 B096\
    00.145;32063 B09600.146;32218 B09600.147;32619 B09600.148;33170 B09600.149;32218 B09600.150;37\
    016 B09600.151;37062 B09600.152;37178 B09600.153;32619 B09600.154;37062 B09600.155;37231 B0960\
    0.156;37367 B09600.157;33170 B09600.158;37178 B09600.159;37367 B09600.160;37478 B09600.161"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-715225) 67108864, degreeTerms% "08234 1;08237 -\
    1;18087 -1;19054 -1;20038 -1;20824 -1;24657 -1;26028 -1;28142 -2;30325 -2;25739 -1;26162 -1;30\
    418 -1;30521 -1;36780 -1;36826 -1;27618 -1;32218 -1;29707 -1;33170 -1;34918 -1;37016 -1;37105 \
    -2;37178 -2;37038 -1;37062 -1;37289 -1;37367 -1;37423 -1;37478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08237 B09600.199;18087 B09600.162;19054 B09600.131;20038 B09600.163;20824 B09600.133;24657 B09\
    600.164;26028 B09600.135;28142 B09600.165;30325 B09600.137;25739 B09600.166;26162 B09600.139;3\
    0418 B09600.167;30521 B09600.141;28142 B09600.168;30325 B09600.143;36780 B09600.169;36826 B096\
    00.145;27618 B09600.170;32218 B09600.147;29707 B09600.171;33170 B09600.149;34918 B09600.172;37\
    016 B09600.151;37105 B09600.173;37178 B09600.153;37038 B09600.174;37062 B09600.155;37289 B0960\
    0.175;37367 B09600.157;37105 B09600.200;37178 B09600.159;37423 B09600.177;37478 B09600.161"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1338919) 33554432, degreeTerms% "08234 1;08236 \
    -1;18453 -1;19099 -1;20038 -1;20824 -1;25739 -1;26162 -1;28142 -1;30325 -1;25839 -1;26283 -1;3\
    0418 -2;30521 -2;36780 -1;36826 -1;28462 -1;32619 -1;29707 -1;33170 -1;37038 -1;37062 -1;3710\
    5 -1;37178 -1;37206 -1;37231 -1;37289 -2;37367 -2;37423 -1;37478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08236 B09600.199;18453 B09600.178;19099 B09600.132;20038 B09600.163;20824 B09600.133;25739 B09\
    600.179;26162 B09600.136;28142 B09600.165;30325 B09600.137;25839 B09600.180;26283 B09600.140;3\
    0418 B09600.167;30521 B09600.141;30418 B09600.181;30521 B09600.144;36780 B09600.169;36826 B096\
    00.145;28462 B09600.182;32619 B09600.148;29707 B09600.171;33170 B09600.149;37038 B09600.201;37\
    062 B09600.152;37105 B09600.173;37178 B09600.153;37206 B09600.184;37231 B09600.156;37289 B0960\
    0.175;37367 B09600.157;37289 B09600.185;37367 B09600.160;37423 B09600.177;37478 B09600.161"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-715225) 67108864, degreeTerms% "08234 1;08237 \
    -1;18087 -1;19054 -1;24657 -1;26028 -1;25739 -1;26162 -1;28142 -2;30325 -2;20038 -1;20824 -1;3\
    0418 -1;30521 -1;36780 -1;36826 -1;27618 -1;32218 -1;34918 -1;37016 -1;37038 -1;37062 -1;3710\
    5 -2;37178 -2;29707 -1;33170 -1;37289 -1;37367 -1;37423 -1;37478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08237 B09600.199;18087 B09600.162;19054 B09600.131;20038 B09600.163;20824 B09600.133;24657 B09\
    600.164;26028 B09600.135;28142 B09600.165;30325 B09600.137;25739 B09600.166;26162 B09600.139;3\
    0418 B09600.167;30521 B09600.141;28142 B09600.168;30325 B09600.143;36780 B09600.169;36826 B096\
    00.145;27618 B09600.170;32218 B09600.147;29707 B09600.171;33170 B09600.149;34918 B09600.172;37\
    016 B09600.151;37105 B09600.173;37178 B09600.153;37038 B09600.174;37062 B09600.155;37289 B0960\
    0.175;37367 B09600.157;37105 B09600.200;37178 B09600.159;37423 B09600.177;37478 B09600.161"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1338919) 33554432, degreeTerms% "08234 1;0\
    8236 -1;18453 -1;19099 -1;25739 -1;26162 -1;25839 -1;26283 -1;30418 -2;30521 -2;20038 -1;2\
    0824 -1;28142 -1;30325 -1;36780 -1;36826 -1;28462 -1;32619 -1;37038 -1;37062 -1;37206 -1;3\
    7231 -1;37289 -2;37367 -2;29707 -1;33170 -1;37105 -1;37178 -1;37423 -1;37478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08236 B09600.199;18453 B09600.178;19099 B09600.132;20038 B09600.163;20824 B09600.133;25739 B09\
    600.179;26162 B09600.136;28142 B09600.165;30325 B09600.137;25839 B09600.180;26283 B09600.140;3\
    0418 B09600.167;30521 B09600.141;30418 B09600.181;30521 B09600.144;36780 B09600.169;36826 B096\
    00.145;28462 B09600.182;32619 B09600.148;29707 B09600.171;33170 B09600.149;37038 B09600.201;37\
    062 B09600.152;37105 B09600.173;37178 B09600.153;37206 B09600.184;37231 B09600.156;37289 B0960\
    0.175;37367 B09600.157;37289 B09600.185;37367 B09600.160;37423 B09600.177;37478 B09600.161"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1281177) 33554432, degreeTerms% "08234 1;0\
    8235 -1;25979 -1;32063 -1;27618 -2;32218 -2;28462 -2;32619 -2;29707 -2;33170 -2;34918 -1;3\
    7016 -1;37038 -2;37062 -2;37105 -2;37178 -2;37206 -1;37231 -1;37289 -2;37367 -2;37423 -1;3\
    7478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08235 B09600.199;25979 B09600.192;32063 B09600.146;27618 B09600.170;32218 B09600.147;28462 B09\
    600.182;32619 B09600.148;29707 B09600.171;33170 B09600.149;27618 B09600.188;32218 B09600.150;3\
    4918 B09600.172;37016 B09600.151;37038 B09600.201;37062 B09600.152;37105 B09600.173;37178 B096\
    00.153;28462 B09600.191;32619 B09600.154;37038 B09600.174;37062 B09600.155;37206 B09600.184;37\
    231 B09600.156;37289 B09600.175;37367 B09600.157;29707 B09600.189;33170 B09600.158;37105 B0960\
    0.200;37178 B09600.159;37289 B09600.185;37367 B09600.160;37423 B09600.177;37478 B09600.161"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-223171) 16777216, degreeTerms% "08239 1;08\
    245 -1;17681 -1;19056 -1;19101 -1;20825 -1;19064 -1;26030 -1;26173 -1;30326 -1;19109 -1;26\
    164 -1;26285 -1;30522 -1;20832 -1;30334 -1;30541 -1;36827 -1;32062 -1;32217 -1;32618 -1;33\
    169 -1;32260 -1;37017 -1;37063 -1;37179 -1;32637 -1;37072 -1;37232 -1;37368 -1;33222 -1;37\
    185 -1;37374 -1;37479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08245 B09600.129;17681 B09600.130;19056 B09600.131;19101 B09600.132;20825 B09600.133;19064 B09\
    600.134;26030 B09600.135;26173 B09600.136;30326 B09600.137;19109 B09600.138;26164 B09600.139;2\
    6285 B09600.140;30522 B09600.141;20832 B09600.142;30334 B09600.143;30541 B09600.144;36827 B096\
    00.145;32062 B09600.146;32217 B09600.147;32618 B09600.148;33169 B09600.149;32260 B09600.150;37\
    017 B09600.151;37063 B09600.152;37179 B09600.153;32637 B09600.154;37072 B09600.155;37232 B0960\
    0.156;37368 B09600.157;33222 B09600.158;37185 B09600.159;37374 B09600.160;37479 B09600.161"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-570403) 33554432, degreeTerms% "08239 1;08\
    244 -1;18088 -1;19056 -1;20039 -1;20825 -1;24660 -1;26030 -1;28143 -1;30326 -1;25740 -1;26\
    164 -1;30419 -1;30522 -1;28185 -1;30334 -1;36781 -1;36827 -1;27616 -1;32217 -1;29706 -1;33\
    169 -1;34920 -1;37017 -1;37106 -1;37179 -1;37044 -1;37072 -1;37290 -1;37368 -1;37122 -1;37\
    185 -1;37424 -1;37479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08244 B09600.129;18088 B09600.162;19056 B09600.131;20039 B09600.163;20825 B09600.133;24660 B09\
    600.164;26030 B09600.135;28143 B09600.165;30326 B09600.137;25740 B09600.166;26164 B09600.139;3\
    0419 B09600.167;30522 B09600.141;28185 B09600.168;30334 B09600.143;36781 B09600.169;36827 B096\
    00.145;27616 B09600.170;32217 B09600.147;29706 B09600.171;33169 B09600.149;34920 B09600.172;37\
    017 B09600.151;37106 B09600.173;37179 B09600.153;37044 B09600.174;37072 B09600.155;37290 B0960\
    0.175;37368 B09600.157;37122 B09600.176;37185 B09600.159;37424 B09600.177;37479 B09600.161"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2599653) 67108864, degreeTerms% "08239 1;0\
    8243 -1;18454 -1;19101 -1;20039 -1;20825 -1;25748 -1;26173 -1;28143 -1;30326 -1;25840 -1;2\
    6285 -1;30419 -1;30522 -1;30426 -1;30541 -1;36781 -1;36827 -1;28460 -1;32618 -1;29706 -1;3\
    3169 -1;37039 -1;37063 -1;37106 -1;37179 -1;37207 -1;37232 -1;37290 -1;37368 -1;37296 -1;3\
    7374 -1;37424 -1;37479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08243 B09600.129;18454 B09600.178;19101 B09600.132;20039 B09600.163;20825 B09600.133;25748 B09\
    600.179;26173 B09600.136;28143 B09600.165;30326 B09600.137;25840 B09600.180;26285 B09600.140;3\
    0419 B09600.167;30522 B09600.141;30426 B09600.181;30541 B09600.144;36781 B09600.169;36827 B096\
    00.145;28460 B09600.182;32618 B09600.148;29706 B09600.171;33169 B09600.149;37039 B09600.201;37\
    063 B09600.152;37106 B09600.173;37179 B09600.153;37207 B09600.184;37232 B09600.156;37290 B0960\
    0.175;37368 B09600.157;37296 B09600.185;37374 B09600.160;37424 B09600.177;37479 B09600.161"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09712


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2170363) 33554432, degreeTerms% "08239 1;08\
    242 -1;18110 -1;19064 -1;24660 -1;26030 -1;25748 -1;26173 -1;28143 -1;30326 -1;20062 -1;20\
    832 -1;28185 -1;30334 -1;30426 -1;30541 -1;36781 -1;36827 -1;27630 -1;32260 -1;34920 -1;37\
    017 -1;37039 -1;37063 -1;37106 -1;37179 -1;29749 -1;33222 -1;37122 -1;37185 -1;37296 -1;37\
    374 -1;37424 -1;37479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08242 B09600.129;18110 B09600.186;19064 B09600.134;24660 B09600.164;26030 B09600.135;25748 B09\
    600.179;26173 B09600.136;28143 B09600.165;30326 B09600.137;20062 B09600.187;20832 B09600.142;2\
    8185 B09600.168;30334 B09600.143;30426 B09600.181;30541 B09600.144;36781 B09600.169;36827 B096\
    00.145;27630 B09600.202;32260 B09600.150;34920 B09600.172;37017 B09600.151;37039 B09600.201;37\
    063 B09600.152;37106 B09600.173;37179 B09600.153;29749 B09600.189;33222 B09600.158;37122 B0960\
    0.176;37185 B09600.159;37296 B09600.185;37374 B09600.160;37424 B09600.177;37479 B09600.161"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2133205) 67108864, degreeTerms% "08239 1;08\
    241 -1;18458 -1;19109 -1;25740 -1;26164 -1;25840 -1;26285 -1;30419 -1;30522 -1;20062 -1;20\
    832 -1;28185 -1;30334 -1;30426 -1;30541 -1;36781 -1;36827 -1;28474 -1;32637 -1;37044 -1;37\
    072 -1;37207 -1;37232 -1;37290 -1;37368 -1;29749 -1;33222 -1;37122 -1;37185 -1;37296 -1;37\
    374 -1;37424 -1;37479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08241 B09600.129;18458 B09600.190;19109 B09600.138;25740 B09600.166;26164 B09600.139;25840 B09\
    600.180;26285 B09600.140;30419 B09600.167;30522 B09600.141;20062 B09600.187;20832 B09600.142;2\
    8185 B09600.168;30334 B09600.143;30426 B09600.181;30541 B09600.144;36781 B09600.169;36827 B096\
    00.145;28474 B09600.191;32637 B09600.154;37044 B09600.174;37072 B09600.155;37207 B09600.184;37\
    232 B09600.156;37290 B09600.175;37368 B09600.157;29749 B09600.189;33222 B09600.158;37122 B0960\
    0.176;37185 B09600.159;37296 B09600.185;37374 B09600.160;37424 B09600.177;37479 B09600.161"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1142243) 33554432, degreeTerms% "08239 1;08\
    240 -1;25962 -1;32062 -1;27616 -1;32217 -1;28460 -1;32618 -1;29706 -1;33169 -1;27630 -1;32\
    260 -1;34920 -1;37017 -1;37039 -1;37063 -1;37106 -1;37179 -1;28474 -1;32637 -1;37044 -1;37\
    072 -1;37207 -1;37232 -1;37290 -1;37368 -1;29749 -1;33222 -1;37122 -1;37185 -1;37296 -1;37\
    374 -1;37424 -1;37479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08240 B09600.129;25962 B09600.192;32062 B09600.146;27616 B09600.170;32217 B09600.147;28460 B09\
    600.182;32618 B09600.148;29706 B09600.171;33169 B09600.149;27630 B09600.202;32260 B09600.150;3\
    4920 B09600.172;37017 B09600.151;37039 B09600.201;37063 B09600.152;37106 B09600.173;37179 B096\
    00.153;28474 B09600.191;32637 B09600.154;37044 B09600.174;37072 B09600.155;37207 B09600.184;37\
    232 B09600.156;37290 B09600.175;37368 B09600.157;29749 B09600.189;33222 B09600.158;37122 B0960\
    0.176;37185 B09600.159;37296 B09600.185;37374 B09600.160;37424 B09600.177;37479 B09600.161"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02587 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-339267) 33554432, degreeTerms% "02587 1;02588 -\
    1;08252 -1;09811 -1;10363 -1;11086 -1;09881 -1;13037 -1;13467 -1;13841 -1;10390 -1;13507 -1;14\
    656 -1;14729 -1;11160 -1;13883 -1;14775 -1;15058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02588 B09600.97;08252 B09600.98;09811 B09600.99;09881 B09600.100;13037 B09600.101;10363 B09600\
    .102;11086 B09600.103;13467 B09600.104;13841 B09600.105;10390 B09600.203;13507 B09600.194;1116\
    0 B09600.108;13883 B09600.109;14656 B09600.204;14729 B09600.111;14775 B09600.196;15058 B09600.\
    113"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02587 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (143895) 33554432, degreeTerms% "02587 1;0260\
    2 -1;05506 -1;09811 -1;07719 -1;11086 -1;07639 -1;13037 -1;10433 -1;13841 -1;09632 -1;1350\
    7 -1;12844 -1;14729 -1;10454 -1;13883 -1;13643 -1;15058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02602 B09600.97;05506 B09600.114;07639 B09600.115;07719 B09600.116;10433 B09600.117;09632 B096\
    00.205;10454 B09600.119;12844 B09600.120;13643 B09600.121;09811 B09600.99;13037 B09600.101;110\
    86 B09600.103;13841 B09600.105;13507 B09600.194;13883 B09600.109;14729 B09600.111;15058 B09600\
    .113"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02587 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (157381) 16777216, degreeTerms% "02587 1;0259\
    3 -1;06343 -1;10363 -1;07719 -1;11086 -1;09646 -1;13467 -1;10433 -1;13841 -1;12529 -1;1465\
    6 -1;12844 -1;14729 -1;12856 -1;14775 -1;13643 -1;15058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02593 B09600.97;06343 B09600.122;07719 B09600.116;09646 B09600.123;10433 B09600.117;12529 B096\
    00.124;12844 B09600.120;12856 B09600.125;13643 B09600.121;10363 B09600.102;11086 B09600.103;13\
    467 B09600.104;13841 B09600.105;14656 B09600.204;14729 B09600.111;14775 B09600.196;15058 B0960\
    0.113"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02587 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1897775) 67108864, degreeTerms% "02587 1;02597 -\
    1;05527 -1;09881 -1;07639 -1;13037 -1;09646 -1;13467 -1;10433 -1;13841 -1;07745 -1;11160 -1;10\
    454 -1;13883 -1;12856 -1;14775 -1;13643 -1;15058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02597 B09600.97;05527 B09600.126;07639 B09600.115;09646 B09600.123;10433 B09600.117;07745 B096\
    00.127;10454 B09600.119;12856 B09600.125;13643 B09600.121;09881 B09600.100;13037 B09600.101;13\
    467 B09600.104;13841 B09600.105;11160 B09600.108;13883 B09600.109;14775 B09600.196;15058 B0960\
    0.113"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02587 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (517023) 67108864, degreeTerms% "02587 1;0259\
    0 -1;06357 -1;10390 -1;09632 -1;13507 -1;12529 -1;14656 -1;12844 -1;14729 -1;07745 -1;1116\
    0 -1;10454 -1;13883 -1;12856 -1;14775 -1;13643 -1;15058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02590 B09600.97;06357 B09600.128;09632 B09600.205;07745 B09600.127;10454 B09600.119;12529 B096\
    00.124;12844 B09600.120;12856 B09600.125;13643 B09600.121;10390 B09600.203;13507 B09600.194;11\
    160 B09600.108;13883 B09600.109;14656 B09600.204;14729 B09600.111;14775 B09600.196;15058 B0960\
    0.113"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (142793) 16777216, degreeTerms% "08246 1;0825\
    2 -1;17682 -1;19057 -1;19105 -1;20826 -1;19065 -1;26031 -1;26177 -1;30327 -1;19113 -1;2616\
    8 -1;26291 -1;30525 -1;20833 -1;30335 -1;30544 -1;36832 -1;32058 -1;32212 -1;32615 -1;3316\
    3 -1;32235 -1;37021 -1;37069 -1;37180 -1;32625 -1;37077 -1;37239 -1;37369 -1;33189 -1;3718\
    6 -1;37375 -1;37480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08252 B09600.129;17682 B09600.130;19057 B09600.131;19105 B09600.132;20826 B09600.133;19065 B09\
    600.134;26031 B09600.135;26177 B09600.136;30327 B09600.137;19113 B09600.138;26168 B09600.139;2\
    6291 B09600.140;30525 B09600.141;20833 B09600.142;30335 B09600.143;30544 B09600.144;36832 B096\
    00.145;32058 B09600.146;32212 B09600.147;32615 B09600.148;33163 B09600.149;32235 B09600.150;37\
    021 B09600.151;37069 B09600.152;37180 B09600.153;32625 B09600.154;37077 B09600.155;37239 B0960\
    0.156;37369 B09600.157;33189 B09600.158;37186 B09600.159;37375 B09600.160;37480 B09600.161"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1268695) 67108864, degreeTerms% "08246 1;08\
    251 -1;18084 -1;19057 -1;20034 -1;20826 -1;24649 -1;26031 -1;28136 -1;30327 -1;25744 -1;26\
    168 -1;30421 -1;30525 -1;28151 -1;30335 -1;36786 -1;36832 -1;27611 -1;32212 -1;29701 -1;33\
    163 -1;34907 -1;37021 -1;37098 -1;37180 -1;37049 -1;37077 -1;37291 -1;37369 -1;37113 -1;37\
    186 -1;37425 -1;37480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08251 B09600.129;18084 B09600.162;19057 B09600.131;20034 B09600.163;20826 B09600.133;24649 B09\
    600.164;26031 B09600.135;28136 B09600.165;30327 B09600.137;25744 B09600.166;26168 B09600.139;3\
    0421 B09600.167;30525 B09600.141;28151 B09600.168;30335 B09600.143;36786 B09600.169;36832 B096\
    00.145;27611 B09600.170;32212 B09600.147;29701 B09600.171;33163 B09600.149;34907 B09600.172;37\
    021 B09600.151;37098 B09600.173;37180 B09600.153;37049 B09600.206;37077 B09600.155;37291 B0960\
    0.175;37369 B09600.157;37113 B09600.200;37186 B09600.159;37425 B09600.177;37480 B09600.161"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-838825) 33554432, degreeTerms% "08246 1;08\
    250 -1;18455 -1;19105 -1;20034 -1;20826 -1;25752 -1;26177 -1;28136 -1;30327 -1;25846 -1;26\
    291 -1;30421 -1;30525 -1;30428 -1;30544 -1;36786 -1;36832 -1;28458 -1;32615 -1;29701 -1;33\
    163 -1;37038 -1;37069 -1;37098 -1;37180 -1;37214 -1;37239 -1;37291 -1;37369 -1;37297 -1;37\
    375 -1;37425 -1;37480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08250 B09600.129;18455 B09600.178;19105 B09600.132;20034 B09600.163;20826 B09600.133;25752 B09\
    600.179;26177 B09600.136;28136 B09600.165;30327 B09600.137;25846 B09600.180;26291 B09600.140;3\
    0421 B09600.167;30525 B09600.141;30428 B09600.181;30544 B09600.144;36786 B09600.169;36832 B096\
    00.145;28458 B09600.182;32615 B09600.148;29701 B09600.171;33163 B09600.149;37038 B09600.183;37\
    069 B09600.152;37098 B09600.173;37180 B09600.153;37214 B09600.184;37239 B09600.156;37291 B0960\
    0.175;37369 B09600.157;37297 B09600.185;37375 B09600.160;37425 B09600.177;37480 B09600.161"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1705277) 67108864, degreeTerms% "08246 1;0\
    8249 -1;18094 -1;19065 -1;24649 -1;26031 -1;25752 -1;26177 -1;28136 -1;30327 -1;20044 -1;2\
    0833 -1;28151 -1;30335 -1;30428 -1;30544 -1;36786 -1;36832 -1;27618 -1;32235 -1;34907 -1;3\
    7021 -1;37038 -1;37069 -1;37098 -1;37180 -1;29724 -1;33189 -1;37113 -1;37186 -1;37297 -1;3\
    7375 -1;37425 -1;37480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08249 B09600.129;18094 B09600.186;19065 B09600.134;24649 B09600.164;26031 B09600.135;25752 B09\
    600.179;26177 B09600.136;28136 B09600.165;30327 B09600.137;20044 B09600.187;20833 B09600.142;2\
    8151 B09600.168;30335 B09600.143;30428 B09600.181;30544 B09600.144;36786 B09600.169;36832 B096\
    00.145;27618 B09600.202;32235 B09600.150;34907 B09600.172;37021 B09600.151;37038 B09600.183;37\
    069 B09600.152;37098 B09600.173;37180 B09600.153;29724 B09600.189;33189 B09600.158;37113 B0960\
    0.200;37186 B09600.159;37297 B09600.185;37375 B09600.160;37425 B09600.177;37480 B09600.161"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2317131) 67108864, degreeTerms% "08246 1;0\
    8248 -1;18459 -1;19113 -1;25744 -1;26168 -1;25846 -1;26291 -1;30421 -1;30525 -1;20044 -1;2\
    0833 -1;28151 -1;30335 -1;30428 -1;30544 -1;36786 -1;36832 -1;28467 -1;32625 -1;37049 -1;3\
    7077 -1;37214 -1;37239 -1;37291 -1;37369 -1;29724 -1;33189 -1;37113 -1;37186 -1;37297 -1;3\
    7375 -1;37425 -1;37480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08248 B09600.129;18459 B09600.190;19113 B09600.138;25744 B09600.166;26168 B09600.139;25846 B09\
    600.180;26291 B09600.140;30421 B09600.167;30525 B09600.141;20044 B09600.187;20833 B09600.142;2\
    8151 B09600.168;30335 B09600.143;30428 B09600.181;30544 B09600.144;36786 B09600.169;36832 B096\
    00.145;28467 B09600.191;32625 B09600.154;37049 B09600.206;37077 B09600.155;37214 B09600.184;37\
    239 B09600.156;37291 B09600.175;37369 B09600.157;29724 B09600.189;33189 B09600.158;37113 B0960\
    0.200;37186 B09600.159;37297 B09600.185;37375 B09600.160;37425 B09600.177;37480 B09600.161"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2443115) 33554432, degreeTerms% "08246 1;0\
    8247 -1;25971 -1;32058 -1;27611 -1;32212 -1;28458 -1;32615 -1;29701 -1;33163 -1;27618 -1;3\
    2235 -1;34907 -1;37021 -1;37038 -1;37069 -1;37098 -1;37180 -1;28467 -1;32625 -1;37049 -1;3\
    7077 -1;37214 -1;37239 -1;37291 -1;37369 -1;29724 -1;33189 -1;37113 -1;37186 -1;37297 -1;3\
    7375 -1;37425 -1;37480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08247 B09600.129;25971 B09600.192;32058 B09600.146;27611 B09600.170;32212 B09600.147;28458 B09\
    600.182;32615 B09600.148;29701 B09600.171;33163 B09600.149;27618 B09600.202;32235 B09600.150;3\
    4907 B09600.172;37021 B09600.151;37038 B09600.183;37069 B09600.152;37098 B09600.173;37180 B096\
    00.153;28467 B09600.191;32625 B09600.154;37049 B09600.206;37077 B09600.155;37214 B09600.184;37\
    239 B09600.156;37291 B09600.175;37369 B09600.157;29724 B09600.189;33189 B09600.158;37113 B0960\
    0.200;37186 B09600.159;37297 B09600.185;37375 B09600.160;37425 B09600.177;37480 B09600.161"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02642 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (990407) 67108864, degreeTerms% "02642 1;02643 -\
    1;08259 -1;09818 -1;10370 -1;11092 -1;10000 -1;13071 -1;13528 -1;13903 -1;10298 -1;13501 -1;14\
    662 -1;14789 -1;11220 -1;13994 -1;14863 -1;15077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02643 B09600.97;08259 B09600.98;09818 B09600.99;10000 B09600.100;13071 B09600.101;10370 B09600\
    .102;11092 B09600.103;13528 B09600.104;13903 B09600.105;10298 B09600.106;13501 B09600.107;1122\
    0 B09600.108;13994 B09600.109;14662 B09600.110;14789 B09600.111;14863 B09600.112;15077 B09600.\
    113"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02642 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (45537) 4194304, degreeTerms% "02642 1;02657 -1;\
    05548 -1;09818 -1;07758 -1;11092 -1;07656 -1;13071 -1;10538 -1;13903 -1;09626 -1;13501 -1;1288\
    8 -1;14789 -1;10636 -1;13994 -1;13730 -1;15077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02657 B09600.97;05548 B09600.114;07656 B09600.115;07758 B09600.116;10538 B09600.117;09626 B096\
    00.118;10636 B09600.119;12888 B09600.120;13730 B09600.121;09818 B09600.99;13071 B09600.101;110\
    92 B09600.103;13903 B09600.105;13501 B09600.107;13994 B09600.109;14789 B09600.111;15077 B09600\
    .113"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09712
end
end
end
