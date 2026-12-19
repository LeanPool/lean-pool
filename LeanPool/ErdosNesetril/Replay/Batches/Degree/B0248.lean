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
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008

public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows15168
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask05941
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows15936
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P076

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0248 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15872


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13611 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1330413) 67108864, degreeTerms% "13611 1;13\
    613 -1;26186 -1;31457 -1;29402 -1;34100 -1;29787 -1;39024 -1;35950 -1;40091 -1;37057 -1;39\
    500 -1;39502 -1;40651 -1;40916 -1;44389 -1;44393 -1;44633 -1;33392 -1;45148 -1;41225 -1;45\
    451 -1;36184 -1;45657 -1;42181 -1;46249 -1;41915 -1;46366 -1;46381 -1;46449 -1;42231 -1;46\
    457 -1;46485 -1;46572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13613 B15744.0;26186 B15744.49;31457 B15744.50;29402 B15744.51;34100 B15744.52;29787 B15744.9;\
    39024 B15744.10;35950 B15744.11;40091 B15744.12;37057 B15744.37;39500 B15744.38;39502 B15744.3\
    9;40651 B15744.40;40916 B15744.13;44389 B15744.14;44393 B15744.15;44633 B15744.16;33392 B15744\
    .53;45148 B15744.54;41225 B15744.55;45451 B15744.65;36184 B15744.25;45657 B15744.26;42181 B157\
    44.27;46249 B15744.28;41915 B15744.45;46366 B15744.88;46381 B15744.81;46449 B15744.48;42231 B1\
    5744.29;46457 B15744.30;46485 B15744.31;46572 B15744.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13611 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-229279) 16777216, degreeTerms% "13611 1;13612 -\
    1;27002 -1;38342 -1;38349 -1;44924 -1;29828 -1;41014 -1;41033 -1;45345 -1;33375 -1;41189 -1;45\
    131 -1;45434 -1;36169 -1;42139 -1;45630 -1;46231 -1;33392 -1;45148 -1;41225 -1;45451 -1;36184 \
    -1;45657 -1;42181 -1;46249 -1;41915 -1;46366 -1;46381 -1;46449 -1;42231 -1;46457 -1;46485 -1;4\
    6572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13612 B15744.0;27002 B15744.57;38342 B15744.58;38349 B15744.59;44924 B15744.60;29828 B157\
      44.17;41014 B15744.18;41033 B15744.19;45345 B15744.20;33375 B15744.41;41189 B15744.42;45\
      131 B15744.43;45434 B15744.44;36169 B15744.21;42139 B15744.22;45630 B15744.23;46231 B157\
      44.24;33392 B15744.53;45148 B15744.54;41225 B15744.55;45451 B15744.65;36184 B15744.25;45\
      657 B15744.26;42181 B15744.27;46249 B15744.28;41915 B15744.45;46366 B15744.88;46381 B157\
      44.81;46449 B15744.48;42231 B15744.29;46457 B15744.30;46485 B15744.31;46572 B15744.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13618 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1812191) 67108864, degreeTerms% "13618 1;13622 \
    -1;23009 -1;23982 -1;29202 -1;33974 -1;29398 -1;34098 -2;35956 -1;40094 -2;31452 -1;39029 -1;3\
    9499 -1;40650 -1;44396 -1;44634 -1;38352 -1;44925 -1;41069 -1;45346 -1;41219 -1;45450 -2;4220\
    2 -1;46254 -2;45140 -1;45670 -1;46379 -1;46450 -1;46499 -1;46573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13622 B15744.61;23009 B15744.62;23982 B15744.63;29202 B15744.2;33974 B15744.4;29398 B15744.34;\
    34098 B15744.36;35956 B15744.6;40094 B15744.8;31452 B15744.50;34098 B15744.52;39029 B15744.10;\
    40094 B15744.12;39499 B15744.38;40650 B15744.40;44396 B15744.14;44634 B15744.16;38352 B15744.5\
    8;44925 B15744.60;41069 B15744.18;45346 B15744.20;41219 B15744.42;45450 B15744.44;42202 B15744\
    .22;46254 B15744.24;45140 B15744.54;45450 B15744.65;45670 B15744.26;46254 B15744.28;46379 B157\
    44.88;46450 B15744.48;46499 B15744.30;46573 B15744.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13618 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1812191) 67108864, degreeTerms% "13618 1;13622 \
    -1;23009 -1;23982 -1;29202 -1;33974 -1;31452 -1;34098 -2;39029 -1;40094 -2;29398 -1;35956 -1;3\
    9499 -1;40650 -1;44396 -1;44634 -1;38352 -1;44925 -1;41069 -1;45346 -1;45140 -1;45450 -2;4567\
    0 -1;46254 -2;41219 -1;42202 -1;46379 -1;46450 -1;46499 -1;46573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13622 B15744.61;23009 B15744.62;23982 B15744.63;29202 B15744.2;33974 B15744.4;29398 B15744.34;\
    34098 B15744.36;35956 B15744.6;40094 B15744.8;31452 B15744.50;34098 B15744.52;39029 B15744.10;\
    40094 B15744.12;39499 B15744.38;40650 B15744.40;44396 B15744.14;44634 B15744.16;38352 B15744.5\
    8;44925 B15744.60;41069 B15744.18;45346 B15744.20;41219 B15744.42;45450 B15744.44;42202 B15744\
    .22;46254 B15744.24;45140 B15744.54;45450 B15744.65;45670 B15744.26;46254 B15744.28;46379 B157\
    44.88;46450 B15744.48;46499 B15744.30;46573 B15744.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13618 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1969871) 67108864, degreeTerms% "13618 1;13621 \
    -1;25725 -1;29202 -2;33974 -1;29805 -2;35956 -2;39029 -2;40094 -2;40938 -1;44396 -2;44634 -1;2\
    9854 -1;41069 -2;45346 -1;36198 -2;42202 -2;45670 -2;46254 -2;42265 -1;46499 -2;46573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13621 B15744.0;25725 B15744.1;29202 B15744.2;29202 B15744.3;33974 B15744.4;29805 B15744.5;3595\
    6 B15744.6;39029 B15744.7;40094 B15744.8;29805 B15744.9;39029 B15744.10;35956 B15744.11;40094 \
    B15744.12;40938 B15744.13;44396 B15744.14;44396 B15744.15;44634 B15744.16;29854 B15744.17;4106\
    9 B15744.18;41069 B15744.19;45346 B15744.20;36198 B15744.21;42202 B15744.22;45670 B15744.23;46\
    254 B15744.24;36198 B15744.25;45670 B15744.26;42202 B15744.27;46254 B15744.28;42265 B15744.29;\
    46499 B15744.30;46499 B15744.31;46573 B15744.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13618 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-159023) 8388608, degreeTerms% "13618 1;1362\
    0 -1;26180 -1;29398 -1;31452 -1;34098 -1;29805 -1;35956 -1;39029 -1;40094 -1;37055 -1;3949\
    9 -2;40650 -1;40938 -1;44396 -2;44634 -1;33385 -1;41219 -1;45140 -1;45450 -1;36198 -1;4220\
    2 -1;45670 -1;46254 -1;41914 -1;46379 -2;46450 -1;42265 -1;46499 -2;46573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13620 B15744.61;26180 B15744.33;29398 B15744.34;31452 B15744.35;34098 B15744.36;29805 B15\
      744.5;35956 B15744.6;39029 B15744.7;40094 B15744.8;37055 B15744.37;39499 B15744.38;3949\
      9 B15744.39;40650 B15744.40;40938 B15744.13;44396 B15744.14;44396 B15744.15;44634 B15744\
      .16;33385 B15744.41;41219 B15744.42;45140 B15744.71;45450 B15744.44;36198 B15744.21;4220\
      2 B15744.22;45670 B15744.23;46254 B15744.24;41914 B15744.86;46379 B15744.88;46379 B15744\
      .81;46450 B15744.48;42265 B15744.29;46499 B15744.30;46499 B15744.31;46573 B15744.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13618 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-159023) 8388608, degreeTerms% "13618 1;1362\
    0 -1;26180 -1;31452 -1;29398 -1;34098 -1;29805 -1;39029 -1;35956 -1;40094 -1;37055 -1;3949\
    9 -2;40650 -1;40938 -1;44396 -2;44634 -1;33385 -1;45140 -1;41219 -1;45450 -1;36198 -1;4567\
    0 -1;42202 -1;46254 -1;41914 -1;46379 -2;46450 -1;42265 -1;46499 -2;46573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13620 B15744.61;26180 B15744.33;29398 B15744.34;31452 B15744.35;34098 B15744.36;29805 B15\
      744.5;35956 B15744.6;39029 B15744.7;40094 B15744.8;37055 B15744.37;39499 B15744.38;3949\
      9 B15744.39;40650 B15744.40;40938 B15744.13;44396 B15744.14;44396 B15744.15;44634 B15744\
      .16;33385 B15744.41;41219 B15744.42;45140 B15744.71;45450 B15744.44;36198 B15744.21;4220\
      2 B15744.22;45670 B15744.23;46254 B15744.24;41914 B15744.86;46379 B15744.88;46379 B15744\
      .81;46450 B15744.48;42265 B15744.29;46499 B15744.30;46499 B15744.31;46573 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13618 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1046705) 67108864, degreeTerms% "13618 1;13619 \
    -1;27010 -1;38352 -2;44925 -1;29854 -1;41069 -2;45346 -1;33385 -2;41219 -2;45140 -2;45450 -2;3\
    6198 -2;42202 -2;45670 -2;46254 -2;41914 -1;46379 -2;46450 -1;42265 -1;46499 -2;46573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13619 B15744.0;27010 B15744.57;38352 B15744.58;38352 B15744.59;44925 B15744.60;29854 B157\
      44.17;41069 B15744.18;41069 B15744.19;45346 B15744.20;33385 B15744.41;41219 B15744.42;45\
      140 B15744.71;45450 B15744.44;36198 B15744.21;42202 B15744.22;45670 B15744.23;46254 B157\
      44.24;33385 B15744.53;45140 B15744.54;41219 B15744.55;45450 B15744.65;36198 B15744.25;45\
      670 B15744.26;42202 B15744.27;46254 B15744.28;41914 B15744.86;46379 B15744.88;46379 B157\
      44.81;46450 B15744.48;42265 B15744.29;46499 B15744.30;46499 B15744.31;46573 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13623 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1047935) 67108864, degreeTerms% "13623 1;13627 \
    -1;23010 -1;23983 -1;29281 -1;33975 -1;29491 -1;34104 -2;36043 -1;40095 -2;31473 -1;39032 -1;3\
    9514 -1;40656 -1;44400 -1;44635 -1;38555 -1;44926 -1;41607 -1;45347 -1;41662 -1;45456 -2;4297\
    2 -1;46256 -2;45309 -1;46199 -1;46394 -1;46574 -1;46725 -1;46825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13627 B15744.90;23010 B15744.91;23983 B15744.92;29281 B15744.93;33975 B15744.94;29491 B15744.9\
    5;34104 B15744.96;36043 B15744.97;40095 B15744.98;31473 B15744.99;34104 B15744.100;39032 B1574\
    4.101;40095 B15744.102;39514 B15744.103;40656 B15744.104;44400 B15744.105;44635 B15744.106;385\
    55 B15744.107;44926 B15744.108;41607 B15744.109;45347 B15744.110;41662 B15744.111;45456 B15744\
    .112;42972 B15744.113;46256 B15744.114;45309 B15744.115;45456 B15744.116;46199 B15744.117;4625\
    6 B15744.118;46394 B15744.119;46574 B15744.120;46725 B15744.121;46825 B15744.122"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13623 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1047935) 67108864, degreeTerms% "13623 1;13627 \
    -1;23010 -1;23983 -1;29281 -1;33975 -1;31473 -1;34104 -2;39032 -1;40095 -2;29491 -1;36043 -1;3\
    9514 -1;40656 -1;44400 -1;44635 -1;38555 -1;44926 -1;41607 -1;45347 -1;45309 -1;45456 -2;4619\
    9 -1;46256 -2;41662 -1;42972 -1;46394 -1;46574 -1;46725 -1;46825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13627 B15744.90;23010 B15744.91;23983 B15744.92;29281 B15744.93;33975 B15744.94;29491 B15744.9\
    5;34104 B15744.96;36043 B15744.97;40095 B15744.98;31473 B15744.99;34104 B15744.100;39032 B1574\
    4.101;40095 B15744.102;39514 B15744.103;40656 B15744.104;44400 B15744.105;44635 B15744.106;385\
    55 B15744.107;44926 B15744.108;41607 B15744.109;45347 B15744.110;41662 B15744.111;45456 B15744\
    .112;42972 B15744.113;46256 B15744.114;45309 B15744.115;45456 B15744.116;46199 B15744.117;4625\
    6 B15744.118;46394 B15744.119;46574 B15744.120;46725 B15744.121;46825 B15744.122"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13623 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-104125) 8388608, degreeTerms% "13623 1;13626 -\
    1;25945 -1;29281 -2;33975 -1;33295 -2;36043 -2;39032 -2;40095 -2;44178 -1;44400 -2;44635 -1;37\
    433 -1;41607 -2;45347 -1;42213 -2;42972 -2;46199 -2;46256 -2;46629 -1;46725 -2;46825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13626 B15744.123;25945 B15744.124;29281 B15744.93;29281 B15744.125;33975 B15744.94;33295 B1574\
    4.126;36043 B15744.97;39032 B15744.127;40095 B15744.98;33295 B15744.128;39032 B15744.101;3604\
    3 B15744.129;40095 B15744.102;44178 B15744.130;44400 B15744.105;44400 B15744.131;44635 B15744.\
    106;37433 B15744.132;41607 B15744.109;41607 B15744.133;45347 B15744.110;42213 B15744.134;4297\
    2 B15744.113;46199 B15744.135;46256 B15744.114;42213 B15744.136;46199 B15744.117;42972 B15744.\
    137;46256 B15744.118;46629 B15744.138;46725 B15744.121;46725 B15744.139;46825 B15744.122"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13623 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-888479) 67108864, degreeTerms% "13623 1;13625 \
    -1;26877 -1;29491 -1;31473 -1;34104 -1;33295 -1;36043 -1;39032 -1;40095 -1;38722 -1;39514 -2;4\
    0656 -1;44178 -1;44400 -2;44635 -1;39504 -1;41662 -1;45309 -1;45456 -1;42213 -1;42972 -1;4619\
    9 -1;46256 -1;46364 -1;46394 -2;46574 -1;46629 -1;46725 -2;46825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13625 B15744.90;26877 B15744.140;29491 B15744.95;31473 B15744.141;34104 B15744.96;33295 B\
      15744.126;36043 B15744.97;39032 B15744.127;40095 B15744.98;38722 B15744.142;39514 B15744\
      .103;39514 B15744.143;40656 B15744.104;44178 B15744.130;44400 B15744.105;44400 B15744.13\
      1;44635 B15744.106;39504 B15744.144;41662 B15744.111;45309 B15744.145;45456 B15744.112;4\
      2213 B15744.134;42972 B15744.113;46199 B15744.135;46256 B15744.114;46364 B15744.146;4639\
      4 B15744.119;46394 B15744.147;46574 B15744.120;46629 B15744.138;46725 B15744.121;46725 B\
      15744.139;46825 B15744.122"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13623 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-888479) 67108864, degreeTerms% "13623 1;13625 \
    -1;26877 -1;31473 -1;29491 -1;34104 -1;33295 -1;39032 -1;36043 -1;40095 -1;38722 -1;39514 -2;4\
    0656 -1;44178 -1;44400 -2;44635 -1;39504 -1;45309 -1;41662 -1;45456 -1;42213 -1;46199 -1;4297\
    2 -1;46256 -1;46364 -1;46394 -2;46574 -1;46629 -1;46725 -2;46825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13625 B15744.90;26877 B15744.140;29491 B15744.95;31473 B15744.141;34104 B15744.96;33295 B\
      15744.126;36043 B15744.97;39032 B15744.127;40095 B15744.98;38722 B15744.142;39514 B15744\
      .103;39514 B15744.143;40656 B15744.104;44178 B15744.130;44400 B15744.105;44400 B15744.13\
      1;44635 B15744.106;39504 B15744.144;41662 B15744.111;45309 B15744.145;45456 B15744.112;4\
      2213 B15744.134;42972 B15744.113;46199 B15744.135;46256 B15744.114;46364 B15744.146;4639\
      4 B15744.119;46394 B15744.147;46574 B15744.120;46629 B15744.138;46725 B15744.121;46725 B\
      15744.139;46825 B15744.122"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13623 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1083713) 67108864, degreeTerms% "13623 1;1\
    3624 -1;36810 -1;38555 -2;44926 -1;37433 -1;41607 -2;45347 -1;39504 -2;41662 -2;45309 -2;4\
    5456 -2;42213 -2;42972 -2;46199 -2;46256 -2;46364 -1;46394 -2;46574 -1;46629 -1;46725 -2;4\
    6825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13624 B15744.123;36810 B15744.148;38555 B15744.107;38555 B15744.149;44926 B15744.108;37433 B15\
    744.132;41607 B15744.109;41607 B15744.133;45347 B15744.110;39504 B15744.144;41662 B15744.111;4\
    5309 B15744.145;45456 B15744.112;42213 B15744.134;42972 B15744.113;46199 B15744.135;46256 B157\
    44.114;39504 B15744.150;45309 B15744.115;41662 B15744.151;45456 B15744.116;42213 B15744.136;46\
    199 B15744.117;42972 B15744.137;46256 B15744.118;46364 B15744.146;46394 B15744.119;46394 B1574\
    4.147;46574 B15744.120;46629 B15744.138;46725 B15744.121;46725 B15744.139;46825 B15744.122"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13628 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1153009) 67108864, degreeTerms% "13628 1;1\
    3634 -1;23011 -1;23984 -1;29270 -1;33976 -1;29492 -1;34105 -1;36034 -1;40096 -1;31475 -1;3\
    4110 -1;39033 -1;40100 -1;39516 -1;40658 -1;44401 -1;44636 -1;38545 -1;44928 -1;41590 -1;4\
    5349 -1;41639 -1;45458 -1;42955 -1;46258 -1;45315 -1;45463 -1;46204 -1;46262 -1;46397 -1;4\
    6577 -1;46726 -1;46826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13634 B15744.123;23011 B15744.91;23984 B15744.92;29270 B15744.93;33976 B15744.94;29492 B15744.\
    95;34105 B15744.96;36034 B15744.97;40096 B15744.98;31475 B15744.99;34110 B15744.100;39033 B157\
    44.101;40100 B15744.102;39516 B15744.103;40658 B15744.104;44401 B15744.105;44636 B15744.106;38\
    545 B15744.107;44928 B15744.108;41590 B15744.109;45349 B15744.110;41639 B15744.111;45458 B1574\
    4.112;42955 B15744.113;46258 B15744.114;45315 B15744.115;45463 B15744.116;46204 B15744.117;462\
    62 B15744.118;46397 B15744.119;46577 B15744.120;46726 B15744.121;46826 B15744.122"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13628 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-548227) 33554432, degreeTerms% "13628 1;13\
    633 -1;23015 -1;23984 -1;29285 -1;33976 -1;31478 -1;34105 -1;39037 -1;40096 -1;29500 -1;34\
    110 -1;36047 -1;40100 -1;39520 -1;40658 -1;44404 -1;44636 -1;38561 -1;44928 -1;41610 -1;45\
    349 -1;45297 -1;45458 -1;46200 -1;46258 -1;41669 -1;45463 -1;42976 -1;46262 -1;46400 -1;46\
    577 -1;46729 -1;46826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13633 B15744.123;23015 B15744.152;23984 B15744.92;29285 B15744.125;33976 B15744.94;31478 B1574\
    4.141;34105 B15744.96;39037 B15744.127;40096 B15744.98;29500 B15744.153;34110 B15744.100;3604\
    7 B15744.129;40100 B15744.102;39520 B15744.143;40658 B15744.104;44404 B15744.131;44636 B15744.\
    106;38561 B15744.149;44928 B15744.108;41610 B15744.133;45349 B15744.110;45297 B15744.145;4545\
    8 B15744.112;46200 B15744.135;46258 B15744.114;41669 B15744.151;45463 B15744.116;42976 B15744.\
    137;46262 B15744.118;46400 B15744.147;46577 B15744.120;46729 B15744.139;46826 B15744.122"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15888


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13628 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-390233) 33554432, degreeTerms% "13628 1;13632 -\
    1;25925 -1;29270 -1;29285 -1;33976 -1;33246 -1;36034 -1;39037 -1;40096 -1;33256 -1;39033 -1;36\
    047 -1;40100 -1;44179 -1;44401 -1;44404 -1;44636 -1;37402 -1;41590 -1;41610 -1;45349 -1;42153 \
    -1;42955 -1;46200 -1;46258 -1;42164 -1;46204 -1;42976 -1;46262 -1;46630 -1;46726 -1;46729 -1;4\
    6826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13632 B15744.123;25925 B15744.124;29270 B15744.93;29285 B15744.125;33976 B15744.94;33246 B1574\
    4.126;36034 B15744.97;39037 B15744.127;40096 B15744.98;33256 B15744.128;39033 B15744.101;3604\
    7 B15744.129;40100 B15744.102;44179 B15744.130;44401 B15744.105;44404 B15744.131;44636 B15744.\
    106;37402 B15744.132;41590 B15744.109;41610 B15744.133;45349 B15744.110;42153 B15744.134;4295\
    5 B15744.113;46200 B15744.135;46258 B15744.114;42164 B15744.136;46204 B15744.117;42976 B15744.\
    137;46262 B15744.118;46630 B15744.138;46726 B15744.121;46729 B15744.139;46826 B15744.122"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13628 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-264845) 16777216, degreeTerms% "13628 1;13631 -\
    1;26878 -1;29492 -1;31478 -1;34105 -1;33246 -1;36034 -1;39037 -1;40096 -1;38724 -1;39516 -1;39\
    520 -1;40658 -1;44179 -1;44401 -1;44404 -1;44636 -1;39500 -1;41639 -1;45297 -1;45458 -1;42153 \
    -1;42955 -1;46200 -1;46258 -1;46366 -1;46397 -1;46400 -1;46577 -1;46630 -1;46726 -1;46729 -1;4\
    6826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13631 B15744.123;26878 B15744.140;29492 B15744.95;31478 B15744.141;34105 B15744.96;33246 B1574\
    4.126;36034 B15744.97;39037 B15744.127;40096 B15744.98;38724 B15744.142;39516 B15744.103;3952\
    0 B15744.143;40658 B15744.104;44179 B15744.130;44401 B15744.105;44404 B15744.131;44636 B15744.\
    106;39500 B15744.144;41639 B15744.111;45297 B15744.145;45458 B15744.112;42153 B15744.134;4295\
    5 B15744.113;46200 B15744.135;46258 B15744.114;46366 B15744.146;46397 B15744.119;46400 B15744.\
    147;46577 B15744.120;46630 B15744.138;46726 B15744.121;46729 B15744.139;46826 B15744.122"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13628 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-90891) 4194304, degreeTerms% "13628 1;1363\
    0 -1;26881 -1;31475 -1;29500 -1;34110 -1;33256 -1;39033 -1;36047 -1;40100 -1;38724 -1;3951\
    6 -1;39520 -1;40658 -1;44179 -1;44401 -1;44404 -1;44636 -1;39506 -1;45315 -1;41669 -1;4546\
    3 -1;42164 -1;46204 -1;42976 -1;46262 -1;46366 -1;46397 -1;46400 -1;46577 -1;46630 -1;4672\
    6 -1;46729 -1;46826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13630 B15744.123;26881 B15744.154;31475 B15744.99;29500 B15744.153;34110 B15744.100;33256 B157\
    44.128;39033 B15744.101;36047 B15744.129;40100 B15744.102;38724 B15744.142;39516 B15744.103;39\
    520 B15744.143;40658 B15744.104;44179 B15744.130;44401 B15744.105;44404 B15744.131;44636 B1574\
    4.106;39506 B15744.150;45315 B15744.115;41669 B15744.151;45463 B15744.116;42164 B15744.136;462\
    04 B15744.117;42976 B15744.137;46262 B15744.118;46366 B15744.146;46397 B15744.119;46400 B15744\
    .147;46577 B15744.120;46630 B15744.138;46726 B15744.121;46729 B15744.139;46826 B15744.122"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13628 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-642109) 33554432, degreeTerms% "13628 1;13629 -\
    1;36800 -1;38545 -1;38561 -1;44928 -1;37402 -1;41590 -1;41610 -1;45349 -1;39500 -1;41639 -1;45\
    297 -1;45458 -1;42153 -1;42955 -1;46200 -1;46258 -1;39506 -1;45315 -1;41669 -1;45463 -1;42164 \
    -1;46204 -1;42976 -1;46262 -1;46366 -1;46397 -1;46400 -1;46577 -1;46630 -1;46726 -1;46729 -1;4\
    6826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13629 B15744.123;36800 B15744.148;38545 B15744.107;38561 B15744.149;44928 B15744.108;37402 B15\
    744.132;41590 B15744.109;41610 B15744.133;45349 B15744.110;39500 B15744.144;41639 B15744.111;4\
    5297 B15744.145;45458 B15744.112;42153 B15744.134;42955 B15744.113;46200 B15744.135;46258 B157\
    44.114;39506 B15744.150;45315 B15744.115;41669 B15744.151;45463 B15744.116;42164 B15744.136;46\
    204 B15744.117;42976 B15744.137;46262 B15744.118;46366 B15744.146;46397 B15744.119;46400 B1574\
    4.147;46577 B15744.120;46630 B15744.138;46726 B15744.121;46729 B15744.139;46826 B15744.122"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13635 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1169671) 67108864, degreeTerms% "13635 1;13\
    641 -1;23012 -1;23985 -1;29282 -1;33977 -1;29493 -1;34106 -1;36045 -1;40098 -1;31474 -1;34\
    109 -1;39034 -1;40101 -1;39515 -1;40657 -1;44402 -1;44637 -1;38556 -1;44929 -1;41609 -1;45\
    350 -1;41664 -1;45459 -1;42974 -1;46259 -1;45312 -1;45462 -1;46205 -1;46263 -1;46396 -1;46\
    576 -1;46727 -1;46827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13641 B15744.123;23012 B15744.91;23985 B15744.92;29282 B15744.93;33977 B15744.94;29493 B15744.\
    95;34106 B15744.96;36045 B15744.97;40098 B15744.98;31474 B15744.99;34109 B15744.100;39034 B157\
    44.101;40101 B15744.102;39515 B15744.103;40657 B15744.104;44402 B15744.105;44637 B15744.106;38\
    556 B15744.107;44929 B15744.108;41609 B15744.109;45350 B15744.110;41664 B15744.111;45459 B1574\
    4.112;42974 B15744.113;46259 B15744.114;45312 B15744.115;45462 B15744.116;46205 B15744.117;462\
    63 B15744.118;46396 B15744.119;46576 B15744.120;46727 B15744.121;46827 B15744.122"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13635 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1682495) 67108864, degreeTerms% "13635 1;13\
    640 -1;23016 -1;23985 -1;29289 -1;33977 -1;31479 -1;34106 -1;39038 -1;40098 -1;29496 -1;34\
    109 -1;36049 -1;40101 -1;39519 -1;40657 -1;44405 -1;44637 -1;38563 -1;44929 -1;41613 -1;45\
    350 -1;45311 -1;45459 -1;46201 -1;46259 -1;41666 -1;45462 -1;42979 -1;46263 -1;46399 -1;46\
    576 -1;46730 -1;46827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13640 B15744.123;23016 B15744.152;23985 B15744.92;29289 B15744.125;33977 B15744.94;31479 B1574\
    4.141;34106 B15744.96;39038 B15744.127;40098 B15744.98;29496 B15744.153;34109 B15744.100;3604\
    9 B15744.129;40101 B15744.102;39519 B15744.143;40657 B15744.104;44405 B15744.131;44637 B15744.\
    106;38563 B15744.149;44929 B15744.108;41613 B15744.133;45350 B15744.110;45311 B15744.145;4545\
    9 B15744.112;46201 B15744.135;46259 B15744.114;41666 B15744.151;45462 B15744.116;42979 B15744.\
    137;46263 B15744.118;46399 B15744.147;46576 B15744.120;46730 B15744.139;46827 B15744.122"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13635 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1758011) 67108864, degreeTerms% "13635 1;13\
    639 -1;25946 -1;29282 -1;29289 -1;33977 -1;33297 -1;36045 -1;39038 -1;40098 -1;33280 -1;39\
    034 -1;36049 -1;40101 -1;44180 -1;44402 -1;44405 -1;44637 -1;37434 -1;41609 -1;41613 -1;45\
    350 -1;42214 -1;42974 -1;46201 -1;46259 -1;42191 -1;46205 -1;42979 -1;46263 -1;46631 -1;46\
    727 -1;46730 -1;46827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13639 B15744.123;25946 B15744.124;29282 B15744.93;29289 B15744.125;33977 B15744.94;33297 B1574\
    4.126;36045 B15744.97;39038 B15744.127;40098 B15744.98;33280 B15744.128;39034 B15744.101;3604\
    9 B15744.129;40101 B15744.102;44180 B15744.130;44402 B15744.105;44405 B15744.131;44637 B15744.\
    106;37434 B15744.132;41609 B15744.109;41613 B15744.133;45350 B15744.110;42214 B15744.134;4297\
    4 B15744.113;46201 B15744.135;46259 B15744.114;42191 B15744.136;46205 B15744.117;42979 B15744.\
    137;46263 B15744.118;46631 B15744.138;46727 B15744.121;46730 B15744.139;46827 B15744.122"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13635 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-876637) 67108864, degreeTerms% "13635 1;13638 -\
    1;26879 -1;29493 -1;31479 -1;34106 -1;33297 -1;36045 -1;39038 -1;40098 -1;38723 -1;39515 -1;39\
    519 -1;40657 -1;44180 -1;44402 -1;44405 -1;44637 -1;39505 -1;41664 -1;45311 -1;45459 -1;42214 \
    -1;42974 -1;46201 -1;46259 -1;46365 -1;46396 -1;46399 -1;46576 -1;46631 -1;46727 -1;46730 -1;4\
    6827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13638 B15744.123;26879 B15744.140;29493 B15744.95;31479 B15744.141;34106 B15744.96;33297 B1574\
    4.126;36045 B15744.97;39038 B15744.127;40098 B15744.98;38723 B15744.142;39515 B15744.103;3951\
    9 B15744.143;40657 B15744.104;44180 B15744.130;44402 B15744.105;44405 B15744.131;44637 B15744.\
    106;39505 B15744.144;41664 B15744.111;45311 B15744.145;45459 B15744.112;42214 B15744.134;4297\
    4 B15744.113;46201 B15744.135;46259 B15744.114;46365 B15744.146;46396 B15744.119;46399 B15744.\
    147;46576 B15744.120;46631 B15744.138;46727 B15744.121;46730 B15744.139;46827 B15744.122"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13635 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-958933) 67108864, degreeTerms% "13635 1;13637 -\
    1;26843 -1;31474 -1;29496 -1;34109 -1;33280 -1;39034 -1;36049 -1;40101 -1;38723 -1;39515 -1;39\
    519 -1;40657 -1;44180 -1;44402 -1;44405 -1;44637 -1;39455 -1;45312 -1;41666 -1;45462 -1;42191 \
    -1;46205 -1;42979 -1;46263 -1;46365 -1;46396 -1;46399 -1;46576 -1;46631 -1;46727 -1;46730 -1;4\
    6827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13637 B15744.123;26843 B15744.154;31474 B15744.99;29496 B15744.153;34109 B15744.100;33280 B157\
    44.128;39034 B15744.101;36049 B15744.129;40101 B15744.102;38723 B15744.142;39515 B15744.103;39\
    519 B15744.143;40657 B15744.104;44180 B15744.130;44402 B15744.105;44405 B15744.131;44637 B1574\
    4.106;39455 B15744.150;45312 B15744.115;41666 B15744.151;45462 B15744.116;42191 B15744.136;462\
    05 B15744.117;42979 B15744.137;46263 B15744.118;46365 B15744.146;46396 B15744.119;46399 B15744\
    .147;46576 B15744.120;46631 B15744.138;46727 B15744.121;46730 B15744.139;46827 B15744.122"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13635 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-591557) 33554432, degreeTerms% "13635 1;13636 -\
    1;36811 -1;38556 -1;38563 -1;44929 -1;37434 -1;41609 -1;41613 -1;45350 -1;39505 -1;41664 -1;45\
    311 -1;45459 -1;42214 -1;42974 -1;46201 -1;46259 -1;39455 -1;45312 -1;41666 -1;45462 -1;42191 \
    -1;46205 -1;42979 -1;46263 -1;46365 -1;46396 -1;46399 -1;46576 -1;46631 -1;46727 -1;46730 -1;4\
    6827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13636 B15744.123;36811 B15744.148;38556 B15744.107;38563 B15744.149;44929 B15744.108;37434 B15\
    744.132;41609 B15744.109;41613 B15744.133;45350 B15744.110;39505 B15744.144;41664 B15744.111;4\
    5311 B15744.145;45459 B15744.112;42214 B15744.134;42974 B15744.113;46201 B15744.135;46259 B157\
    44.114;39455 B15744.150;45312 B15744.115;41666 B15744.151;45462 B15744.116;42191 B15744.136;46\
    205 B15744.117;42979 B15744.137;46263 B15744.118;46365 B15744.146;46396 B15744.119;46399 B1574\
    4.147;46576 B15744.120;46631 B15744.138;46727 B15744.121;46730 B15744.139;46827 B15744.122"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13642 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-326031) 33554432, degreeTerms% "13642 1;13\
    648 -1;23013 -1;23986 -1;29283 -1;33979 -1;29494 -1;34108 -1;36044 -1;40099 -1;31477 -1;34\
    112 -1;39036 -1;40103 -1;39518 -1;40659 -1;44403 -1;44638 -1;38534 -1;44927 -1;41596 -1;45\
    351 -1;41651 -1;45460 -1;42964 -1;46260 -1;45318 -1;45464 -1;46206 -1;46264 -1;46398 -1;46\
    578 -1;46728 -1;46828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13648 B15744.123;23013 B15744.91;23986 B15744.92;29283 B15744.93;33979 B15744.94;29494 B15744.\
    95;34108 B15744.96;36044 B15744.97;40099 B15744.98;31477 B15744.99;34112 B15744.100;39036 B157\
    44.101;40103 B15744.102;39518 B15744.103;40659 B15744.104;44403 B15744.105;44638 B15744.106;38\
    534 B15744.107;44927 B15744.108;41596 B15744.109;45351 B15744.110;41651 B15744.111;45460 B1574\
    4.112;42964 B15744.113;46260 B15744.114;45318 B15744.115;45464 B15744.116;46206 B15744.117;462\
    64 B15744.118;46398 B15744.119;46578 B15744.120;46728 B15744.121;46828 B15744.122"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13642 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-194267) 33554432, degreeTerms% "13642 1;13\
    647 -1;23017 -1;23986 -1;29290 -1;33979 -1;31480 -1;34108 -1;39039 -1;40099 -1;29501 -1;34\
    112 -1;36051 -1;40103 -1;39521 -1;40659 -1;44406 -1;44638 -1;38558 -1;44927 -1;41615 -1;45\
    351 -1;45310 -1;45460 -1;46202 -1;46260 -1;41671 -1;45464 -1;42982 -1;46264 -1;46401 -1;46\
    578 -1;46731 -1;46828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13647 B15744.123;23017 B15744.152;23986 B15744.92;29290 B15744.125;33979 B15744.94;31480 B1574\
    4.141;34108 B15744.96;39039 B15744.127;40099 B15744.98;29501 B15744.153;34112 B15744.100;3605\
    1 B15744.129;40103 B15744.102;39521 B15744.143;40659 B15744.104;44406 B15744.131;44638 B15744.\
    106;38558 B15744.149;44927 B15744.108;41615 B15744.133;45351 B15744.110;45310 B15744.145;4546\
    0 B15744.112;46202 B15744.135;46260 B15744.114;41671 B15744.151;45464 B15744.116;42982 B15744.\
    137;46264 B15744.118;46401 B15744.147;46578 B15744.120;46731 B15744.139;46828 B15744.122"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13642 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1268659) 67108864, degreeTerms% "13642 1;1\
    3646 -1;25947 -1;29283 -1;29290 -1;33979 -1;33296 -1;36044 -1;39039 -1;40099 -1;33298 -1;3\
    9036 -1;36051 -1;40103 -1;44181 -1;44403 -1;44406 -1;44638 -1;37425 -1;41596 -1;41615 -1;4\
    5351 -1;42209 -1;42964 -1;46202 -1;46260 -1;42215 -1;46206 -1;42982 -1;46264 -1;46632 -1;4\
    6728 -1;46731 -1;46828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13646 B15744.123;25947 B15744.124;29283 B15744.93;29290 B15744.125;33979 B15744.94;33296 B1574\
    4.126;36044 B15744.97;39039 B15744.127;40099 B15744.98;33298 B15744.128;39036 B15744.101;3605\
    1 B15744.129;40103 B15744.102;44181 B15744.130;44403 B15744.105;44406 B15744.131;44638 B15744.\
    106;37425 B15744.132;41596 B15744.109;41615 B15744.133;45351 B15744.110;42209 B15744.134;4296\
    4 B15744.113;46202 B15744.135;46260 B15744.114;42215 B15744.136;46206 B15744.117;42982 B15744.\
    137;46264 B15744.118;46632 B15744.138;46728 B15744.121;46731 B15744.139;46828 B15744.122"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13642 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-210041) 33554432, degreeTerms% "13642 1;13\
    645 -1;26880 -1;29494 -1;31480 -1;34108 -1;33296 -1;36044 -1;39039 -1;40099 -1;38725 -1;39\
    518 -1;39521 -1;40659 -1;44181 -1;44403 -1;44406 -1;44638 -1;39482 -1;41651 -1;45310 -1;45\
    460 -1;42209 -1;42964 -1;46202 -1;46260 -1;46367 -1;46398 -1;46401 -1;46578 -1;46632 -1;46\
    728 -1;46731 -1;46828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13645 B15744.123;26880 B15744.140;29494 B15744.95;31480 B15744.141;34108 B15744.96;33296 B1574\
    4.126;36044 B15744.97;39039 B15744.127;40099 B15744.98;38725 B15744.142;39518 B15744.103;3952\
    1 B15744.143;40659 B15744.104;44181 B15744.130;44403 B15744.105;44406 B15744.131;44638 B15744.\
    106;39482 B15744.144;41651 B15744.111;45310 B15744.145;45460 B15744.112;42209 B15744.134;4296\
    4 B15744.113;46202 B15744.135;46260 B15744.114;46367 B15744.146;46398 B15744.119;46401 B15744.\
    147;46578 B15744.120;46632 B15744.138;46728 B15744.121;46731 B15744.139;46828 B15744.122"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13642 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1041713) 67108864, degreeTerms% "13642 1;1\
    3644 -1;26882 -1;31477 -1;29501 -1;34112 -1;33298 -1;39036 -1;36051 -1;40103 -1;38725 -1;3\
    9518 -1;39521 -1;40659 -1;44181 -1;44403 -1;44406 -1;44638 -1;39489 -1;45318 -1;41671 -1;4\
    5464 -1;42215 -1;46206 -1;42982 -1;46264 -1;46367 -1;46398 -1;46401 -1;46578 -1;46632 -1;4\
    6728 -1;46731 -1;46828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13644 B15744.123;26882 B15744.154;31477 B15744.99;29501 B15744.153;34112 B15744.100;33298 B157\
    44.128;39036 B15744.101;36051 B15744.129;40103 B15744.102;38725 B15744.142;39518 B15744.103;39\
    521 B15744.143;40659 B15744.104;44181 B15744.130;44403 B15744.105;44406 B15744.131;44638 B1574\
    4.106;39489 B15744.150;45318 B15744.115;41671 B15744.151;45464 B15744.116;42215 B15744.136;462\
    06 B15744.117;42982 B15744.137;46264 B15744.118;46367 B15744.146;46398 B15744.119;46401 B15744\
    .147;46578 B15744.120;46632 B15744.138;46728 B15744.121;46731 B15744.139;46828 B15744.122"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13642 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-164201) 16777216, degreeTerms% "13642 1;13\
    643 -1;36786 -1;38534 -1;38558 -1;44927 -1;37425 -1;41596 -1;41615 -1;45351 -1;39482 -1;41\
    651 -1;45310 -1;45460 -1;42209 -1;42964 -1;46202 -1;46260 -1;39489 -1;45318 -1;41671 -1;45\
    464 -1;42215 -1;46206 -1;42982 -1;46264 -1;46367 -1;46398 -1;46401 -1;46578 -1;46632 -1;46\
    728 -1;46731 -1;46828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13643 B15744.123;36786 B15744.148;38534 B15744.107;38558 B15744.149;44927 B15744.108;37425 B15\
    744.132;41596 B15744.109;41615 B15744.133;45351 B15744.110;39482 B15744.144;41651 B15744.111;4\
    5310 B15744.145;45460 B15744.112;42209 B15744.134;42964 B15744.113;46202 B15744.135;46260 B157\
    44.114;39489 B15744.150;45318 B15744.115;41671 B15744.151;45464 B15744.116;42215 B15744.136;46\
    206 B15744.117;42982 B15744.137;46264 B15744.118;46367 B15744.146;46398 B15744.119;46401 B1574\
    4.147;46578 B15744.120;46632 B15744.138;46728 B15744.121;46731 B15744.139;46828 B15744.122"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15904


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13649 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-796765) 67108864, degreeTerms% "13649 1;13655 -\
    1;23018 -1;23987 -1;29286 -1;33980 -1;29497 -1;34113 -1;36046 -1;40104 -1;31484 -1;34116 -1;39\
    041 -1;40106 -1;39523 -1;40661 -1;44407 -1;44640 -1;38560 -1;44931 -1;41600 -1;45354 -1;41665 \
    -1;45467 -1;42975 -1;46268 -1;45316 -1;45469 -1;46211 -1;46269 -1;46406 -1;46582 -1;46732 -1;4\
    6829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13655 B15744.123;23018 B15744.91;23987 B15744.92;29286 B15744.93;33980 B15744.94;29497 B15744.\
    95;34113 B15744.96;36046 B15744.97;40104 B15744.98;31484 B15744.99;34116 B15744.100;39041 B157\
    44.101;40106 B15744.102;39523 B15744.103;40661 B15744.104;44407 B15744.105;44640 B15744.106;38\
    560 B15744.107;44931 B15744.108;41600 B15744.155;45354 B15744.110;41665 B15744.111;45467 B1574\
    4.112;42975 B15744.113;46268 B15744.114;45316 B15744.115;45469 B15744.116;46211 B15744.117;462\
    69 B15744.118;46406 B15744.119;46582 B15744.120;46732 B15744.121;46829 B15744.122"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13649 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-342493) 33554432, degreeTerms% "13649 1;13654 -\
    1;23019 -1;23987 -1;29287 -1;33980 -1;31481 -1;34113 -1;39040 -1;40104 -1;29502 -1;34116 -1;36\
    048 -1;40106 -1;39525 -1;40661 -1;44408 -1;44640 -1;38562 -1;44931 -1;41612 -1;45354 -1;45301 \
    -1;45467 -1;46210 -1;46268 -1;41670 -1;45469 -1;42978 -1;46269 -1;46407 -1;46582 -1;46733 -1;4\
    6829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13654 B15744.123;23019 B15744.152;23987 B15744.92;29287 B15744.125;33980 B15744.94;31481 B1574\
    4.141;34113 B15744.96;39040 B15744.127;40104 B15744.98;29502 B15744.153;34116 B15744.100;3604\
    8 B15744.129;40106 B15744.102;39525 B15744.143;40661 B15744.104;44408 B15744.131;44640 B15744.\
    106;38562 B15744.149;44931 B15744.108;41612 B15744.133;45354 B15744.110;45301 B15744.156;4546\
    7 B15744.112;46210 B15744.135;46268 B15744.114;41670 B15744.151;45469 B15744.116;42978 B15744.\
    137;46269 B15744.118;46407 B15744.147;46582 B15744.120;46733 B15744.139;46829 B15744.122"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13649 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1133535) 67108864, degreeTerms% "13649 1;13\
    653 -1;25934 -1;29286 -1;29287 -1;33980 -1;33235 -1;36046 -1;39040 -1;40104 -1;33265 -1;39\
    041 -1;36048 -1;40106 -1;44182 -1;44407 -1;44408 -1;44640 -1;37412 -1;41600 -1;41612 -1;45\
    354 -1;42141 -1;42975 -1;46210 -1;46268 -1;42183 -1;46211 -1;42978 -1;46269 -1;46633 -1;46\
    732 -1;46733 -1;46829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13653 B15744.123;25934 B15744.124;29286 B15744.93;29287 B15744.125;33980 B15744.94;33235 B1574\
    4.126;36046 B15744.97;39040 B15744.127;40104 B15744.98;33265 B15744.128;39041 B15744.101;3604\
    8 B15744.129;40106 B15744.102;44182 B15744.130;44407 B15744.105;44408 B15744.131;44640 B15744.\
    106;37412 B15744.132;41600 B15744.155;41612 B15744.133;45354 B15744.110;42141 B15744.134;4297\
    5 B15744.113;46210 B15744.135;46268 B15744.114;42183 B15744.136;46211 B15744.117;42978 B15744.\
    137;46269 B15744.118;46633 B15744.138;46732 B15744.121;46733 B15744.139;46829 B15744.122"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13649 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-888257) 67108864, degreeTerms% "13649 1;13652 -\
    1;26853 -1;29497 -1;31481 -1;34113 -1;33235 -1;36046 -1;39040 -1;40104 -1;38727 -1;39523 -1;39\
    525 -1;40661 -1;44182 -1;44407 -1;44408 -1;44640 -1;39444 -1;41665 -1;45301 -1;45467 -1;42141 \
    -1;42975 -1;46210 -1;46268 -1;46371 -1;46406 -1;46407 -1;46582 -1;46633 -1;46732 -1;46733 -1;4\
    6829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13652 B15744.123;26853 B15744.140;29497 B15744.95;31481 B15744.141;34113 B15744.96;33235 B1574\
    4.126;36046 B15744.97;39040 B15744.127;40104 B15744.98;38727 B15744.142;39523 B15744.103;3952\
    5 B15744.143;40661 B15744.104;44182 B15744.130;44407 B15744.105;44408 B15744.131;44640 B15744.\
    106;39444 B15744.144;41665 B15744.111;45301 B15744.156;45467 B15744.112;42141 B15744.134;4297\
    5 B15744.113;46210 B15744.135;46268 B15744.114;46371 B15744.146;46406 B15744.119;46407 B15744.\
    147;46582 B15744.120;46633 B15744.138;46732 B15744.121;46733 B15744.139;46829 B15744.122"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13649 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1197515) 67108864, degreeTerms% "13649 1;13\
    651 -1;26883 -1;31484 -1;29502 -1;34116 -1;33265 -1;39041 -1;36048 -1;40106 -1;38727 -1;39\
    523 -1;39525 -1;40661 -1;44182 -1;44407 -1;44408 -1;44640 -1;39507 -1;45316 -1;41670 -1;45\
    469 -1;42183 -1;46211 -1;42978 -1;46269 -1;46371 -1;46406 -1;46407 -1;46582 -1;46633 -1;46\
    732 -1;46733 -1;46829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13651 B15744.123;26883 B15744.154;31484 B15744.99;29502 B15744.153;34116 B15744.100;33265 B157\
    44.128;39041 B15744.101;36048 B15744.129;40106 B15744.102;38727 B15744.142;39523 B15744.103;39\
    525 B15744.143;40661 B15744.104;44182 B15744.130;44407 B15744.105;44408 B15744.131;44640 B1574\
    4.106;39507 B15744.150;45316 B15744.115;41670 B15744.151;45469 B15744.116;42183 B15744.136;462\
    11 B15744.117;42978 B15744.137;46269 B15744.118;46371 B15744.146;46406 B15744.119;46407 B15744\
    .147;46582 B15744.120;46633 B15744.138;46732 B15744.121;46733 B15744.139;46829 B15744.122"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13649 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-785089) 33554432, degreeTerms% "13649 1;13650 -\
    1;36806 -1;38560 -1;38562 -1;44931 -1;37412 -1;41600 -1;41612 -1;45354 -1;39444 -1;41665 -1;45\
    301 -1;45467 -1;42141 -1;42975 -1;46210 -1;46268 -1;39507 -1;45316 -1;41670 -1;45469 -1;42183 \
    -1;46211 -1;42978 -1;46269 -1;46371 -1;46406 -1;46407 -1;46582 -1;46633 -1;46732 -1;46733 -1;4\
    6829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13650 B15744.123;36806 B15744.148;38560 B15744.107;38562 B15744.149;44931 B15744.108;37412 B15\
    744.132;41600 B15744.155;41612 B15744.133;45354 B15744.110;39444 B15744.144;41665 B15744.111;4\
    5301 B15744.156;45467 B15744.112;42141 B15744.134;42975 B15744.113;46210 B15744.135;46268 B157\
    44.114;39507 B15744.150;45316 B15744.115;41670 B15744.151;45469 B15744.116;42183 B15744.136;46\
    211 B15744.117;42978 B15744.137;46269 B15744.118;46371 B15744.146;46406 B15744.119;46407 B1574\
    4.147;46582 B15744.120;46633 B15744.138;46732 B15744.121;46733 B15744.139;46829 B15744.122"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13656 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-809543) 67108864, degreeTerms% "13656 1;13660 -\
    1;23020 -1;23988 -1;29291 -1;33982 -1;29498 -1;34114 -2;36050 -1;40108 -2;31482 -1;39043 -1;39\
    522 -1;40660 -1;44409 -1;44641 -1;38564 -1;44932 -1;41614 -1;45355 -1;41668 -1;45468 -2;42981 \
    -1;46270 -2;45314 -1;46212 -1;46405 -1;46581 -1;46734 -1;46830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13660 B15744.90;23020 B15744.91;23988 B15744.92;29291 B15744.93;33982 B15744.94;29498 B15744.9\
    5;34114 B15744.96;36050 B15744.97;40108 B15744.98;31482 B15744.99;34114 B15744.100;39043 B1574\
    4.101;40108 B15744.102;39522 B15744.103;40660 B15744.104;44409 B15744.105;44641 B15744.106;385\
    64 B15744.107;44932 B15744.108;41614 B15744.109;45355 B15744.110;41668 B15744.111;45468 B15744\
    .112;42981 B15744.113;46270 B15744.114;45314 B15744.115;45468 B15744.116;46212 B15744.117;4627\
    0 B15744.118;46405 B15744.119;46581 B15744.120;46734 B15744.121;46830 B15744.122"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13656 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-809543) 67108864, degreeTerms% "13656 1;13660 -\
    1;23020 -1;23988 -1;29291 -1;33982 -1;31482 -1;34114 -2;39043 -1;40108 -2;29498 -1;36050 -1;39\
    522 -1;40660 -1;44409 -1;44641 -1;38564 -1;44932 -1;41614 -1;45355 -1;45314 -1;45468 -2;46212 \
    -1;46270 -2;41668 -1;42981 -1;46405 -1;46581 -1;46734 -1;46830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13660 B15744.90;23020 B15744.91;23988 B15744.92;29291 B15744.93;33982 B15744.94;29498 B15744.9\
    5;34114 B15744.96;36050 B15744.97;40108 B15744.98;31482 B15744.99;34114 B15744.100;39043 B1574\
    4.101;40108 B15744.102;39522 B15744.103;40660 B15744.104;44409 B15744.105;44641 B15744.106;385\
    64 B15744.107;44932 B15744.108;41614 B15744.109;45355 B15744.110;41668 B15744.111;45468 B15744\
    .112;42981 B15744.113;46270 B15744.114;45314 B15744.115;45468 B15744.116;46212 B15744.117;4627\
    0 B15744.118;46405 B15744.119;46581 B15744.120;46734 B15744.121;46830 B15744.122"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13656 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1567167) 67108864, degreeTerms% "13656 1;13659 \
    -1;25948 -1;29291 -2;33982 -1;33286 -2;36050 -2;39043 -2;40108 -2;44184 -1;44409 -2;44641 -1;3\
    7435 -1;41614 -2;45355 -1;42204 -2;42981 -2;46212 -2;46270 -2;46634 -1;46734 -2;46830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13659 B15744.123;25948 B15744.124;29291 B15744.93;29291 B15744.125;33982 B15744.94;33286 B1574\
    4.126;36050 B15744.97;39043 B15744.127;40108 B15744.98;33286 B15744.128;39043 B15744.101;3605\
    0 B15744.129;40108 B15744.102;44184 B15744.130;44409 B15744.105;44409 B15744.131;44641 B15744.\
    106;37435 B15744.132;41614 B15744.109;41614 B15744.133;45355 B15744.110;42204 B15744.134;4298\
    1 B15744.113;46212 B15744.135;46270 B15744.114;42204 B15744.136;46212 B15744.117;42981 B15744.\
    137;46270 B15744.118;46634 B15744.138;46734 B15744.121;46734 B15744.139;46830 B15744.122"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13656 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-198133) 16777216, degreeTerms% "13656 1;13658 -\
    1;26862 -1;29498 -1;31482 -1;34114 -1;33286 -1;36050 -1;39043 -1;40108 -1;38726 -1;39522 -2;40\
    660 -1;44184 -1;44409 -2;44641 -1;39465 -1;41668 -1;45314 -1;45468 -1;42204 -1;42981 -1;46212 \
    -1;46270 -1;46370 -1;46405 -2;46581 -1;46634 -1;46734 -2;46830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13658 B15744.90;26862 B15744.140;29498 B15744.95;31482 B15744.141;34114 B15744.96;33286 B\
      15744.126;36050 B15744.97;39043 B15744.127;40108 B15744.98;38726 B15744.142;39522 B15744\
      .103;39522 B15744.143;40660 B15744.104;44184 B15744.130;44409 B15744.105;44409 B15744.13\
      1;44641 B15744.106;39465 B15744.144;41668 B15744.111;45314 B15744.145;45468 B15744.112;4\
      2204 B15744.134;42981 B15744.113;46212 B15744.135;46270 B15744.114;46370 B15744.146;4640\
      5 B15744.119;46405 B15744.147;46581 B15744.120;46634 B15744.138;46734 B15744.121;46734 B\
      15744.139;46830 B15744.122"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13656 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-198133) 16777216, degreeTerms% "13656 1;13658 \
    -1;26862 -1;31482 -1;29498 -1;34114 -1;33286 -1;39043 -1;36050 -1;40108 -1;38726 -1;39522 -2;4\
    0660 -1;44184 -1;44409 -2;44641 -1;39465 -1;45314 -1;41668 -1;45468 -1;42204 -1;46212 -1;4298\
    1 -1;46270 -1;46370 -1;46405 -2;46581 -1;46634 -1;46734 -2;46830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13658 B15744.90;26862 B15744.140;29498 B15744.95;31482 B15744.141;34114 B15744.96;33286 B\
      15744.126;36050 B15744.97;39043 B15744.127;40108 B15744.98;38726 B15744.142;39522 B15744\
      .103;39522 B15744.143;40660 B15744.104;44184 B15744.130;44409 B15744.105;44409 B15744.13\
      1;44641 B15744.106;39465 B15744.144;41668 B15744.111;45314 B15744.145;45468 B15744.112;4\
      2204 B15744.134;42981 B15744.113;46212 B15744.135;46270 B15744.114;46370 B15744.146;4640\
      5 B15744.119;46405 B15744.147;46581 B15744.120;46634 B15744.138;46734 B15744.121;46734 B\
      15744.139;46830 B15744.122"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13656 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (56359) 67108864, degreeTerms% "13656 1;1365\
    7 -1;36812 -1;38564 -2;44932 -1;37435 -1;41614 -2;45355 -1;39465 -2;41668 -2;45314 -2;4546\
    8 -2;42204 -2;42981 -2;46212 -2;46270 -2;46370 -1;46405 -2;46581 -1;46634 -1;46734 -2;4683\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13657 B15744.123;36812 B15744.148;38564 B15744.107;38564 B15744.149;44932 B15744.108;37435 B15\
    744.132;41614 B15744.109;41614 B15744.133;45355 B15744.110;39465 B15744.144;41668 B15744.111;4\
    5314 B15744.145;45468 B15744.112;42204 B15744.134;42981 B15744.113;46212 B15744.135;46270 B157\
    44.114;39465 B15744.150;45314 B15744.115;41668 B15744.151;45468 B15744.116;42204 B15744.136;46\
    212 B15744.117;42981 B15744.137;46270 B15744.118;46370 B15744.146;46405 B15744.119;46405 B1574\
    4.147;46581 B15744.120;46634 B15744.138;46734 B15744.121;46734 B15744.139;46830 B15744.122"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13661 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-244823) 16777216, degreeTerms% "13661 1;13\
    667 -1;23021 -1;23989 -1;29269 -1;33983 -1;29503 -1;34117 -1;36033 -1;40109 -1;31485 -1;34\
    167 -1;39045 -1;40155 -1;39539 -1;40671 -1;44411 -1;44642 -1;38544 -1;44945 -1;41588 -1;45\
    369 -1;41637 -1;45483 -1;42953 -1;46271 -1;45336 -1;45533 -1;46235 -1;46305 -1;46408 -1;46\
    583 -1;46735 -1;46831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13667 B15744.123;23021 B15744.91;23989 B15744.92;29269 B15744.93;33983 B15744.94;29503 B15744.\
    95;34117 B15744.96;36033 B15744.97;40109 B15744.98;31485 B15744.99;34167 B15744.100;39045 B157\
    44.101;40155 B15744.102;39539 B15744.103;40671 B15744.104;44411 B15744.105;44642 B15744.106;38\
    544 B15744.107;44945 B15744.108;41588 B15744.109;45369 B15744.110;41637 B15744.111;45483 B1574\
    4.112;42953 B15744.113;46271 B15744.114;45336 B15744.115;45533 B15744.116;46235 B15744.117;463\
    05 B15744.118;46408 B15744.157;46583 B15744.158;46735 B15744.121;46831 B15744.122"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13661 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-137649) 8388608, degreeTerms% "13661 1;13666 -\
    1;23055 -1;23989 -1;29319 -1;33983 -1;31500 -1;34117 -1;39087 -1;40109 -1;29563 -1;34167 -1;36\
    076 -1;40155 -1;39577 -1;40671 -1;44441 -1;44642 -1;38600 -1;44945 -1;41607 -1;45369 -1;45296 \
    -1;45483 -1;46199 -1;46271 -1;41718 -1;45533 -1;42997 -1;46305 -1;46435 -1;46583 -1;46759 -1;4\
    6831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13666 B15744.123;23055 B15744.152;23989 B15744.92;29319 B15744.125;33983 B15744.94;31500 B1574\
    4.141;34117 B15744.96;39087 B15744.127;40109 B15744.98;29563 B15744.153;34167 B15744.100;3607\
    6 B15744.129;40155 B15744.102;39577 B15744.143;40671 B15744.104;44441 B15744.131;44642 B15744.\
    106;38600 B15744.149;44945 B15744.108;41607 B15744.159;45369 B15744.110;45296 B15744.145;4548\
    3 B15744.112;46199 B15744.160;46271 B15744.114;41718 B15744.151;45533 B15744.116;42997 B15744.\
    137;46305 B15744.118;46435 B15744.147;46583 B15744.158;46759 B15744.139;46831 B15744.122"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13661 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-283147) 33554432, degreeTerms% "13661 1;13\
    665 -1;25920 -1;29269 -1;29319 -1;33983 -1;33239 -1;36033 -1;39087 -1;40109 -1;33250 -1;39\
    045 -1;36076 -1;40155 -1;44186 -1;44411 -1;44441 -1;44642 -1;37394 -1;41588 -1;41607 -1;45\
    369 -1;42145 -1;42953 -1;46199 -1;46271 -1;42157 -1;46235 -1;42997 -1;46305 -1;46635 -1;46\
    735 -1;46759 -1;46831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13665 B15744.123;25920 B15744.124;29269 B15744.93;29319 B15744.125;33983 B15744.94;33239 B1574\
    4.126;36033 B15744.97;39087 B15744.127;40109 B15744.98;33250 B15744.128;39045 B15744.101;3607\
    6 B15744.129;40155 B15744.102;44186 B15744.130;44411 B15744.105;44441 B15744.131;44642 B15744.\
    106;37394 B15744.132;41588 B15744.109;41607 B15744.159;45369 B15744.110;42145 B15744.134;4295\
    3 B15744.113;46199 B15744.160;46271 B15744.114;42157 B15744.136;46235 B15744.117;42997 B15744.\
    137;46305 B15744.118;46635 B15744.138;46735 B15744.121;46759 B15744.139;46831 B15744.122"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13661 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-531187) 67108864, degreeTerms% "13661 1;13\
    664 -1;26884 -1;29503 -1;31500 -1;34117 -1;33239 -1;36033 -1;39087 -1;40109 -1;38735 -1;39\
    539 -1;39577 -1;40671 -1;44186 -1;44411 -1;44441 -1;44642 -1;39499 -1;41637 -1;45296 -1;45\
    483 -1;42145 -1;42953 -1;46199 -1;46271 -1;46379 -1;46408 -1;46435 -1;46583 -1;46635 -1;46\
    735 -1;46759 -1;46831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13664 B15744.123;26884 B15744.140;29503 B15744.95;31500 B15744.141;34117 B15744.96;33239 B1574\
    4.126;36033 B15744.97;39087 B15744.127;40109 B15744.98;38735 B15744.142;39539 B15744.103;3957\
    7 B15744.143;40671 B15744.104;44186 B15744.130;44411 B15744.105;44441 B15744.131;44642 B15744.\
    106;39499 B15744.144;41637 B15744.111;45296 B15744.145;45483 B15744.112;42145 B15744.134;4295\
    3 B15744.113;46199 B15744.160;46271 B15744.114;46379 B15744.146;46408 B15744.157;46435 B15744.\
    147;46583 B15744.158;46635 B15744.138;46735 B15744.121;46759 B15744.139;46831 B15744.122"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15920


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13661 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-649851) 67108864, degreeTerms% "13661 1;13663 -\
    1;26899 -1;31485 -1;29563 -1;34167 -1;33250 -1;39045 -1;36076 -1;40155 -1;38735 -1;39539 -1;39\
    577 -1;40671 -1;44186 -1;44411 -1;44441 -1;44642 -1;39511 -1;45336 -1;41718 -1;45533 -1;42157 \
    -1;46235 -1;42997 -1;46305 -1;46379 -1;46408 -1;46435 -1;46583 -1;46635 -1;46735 -1;46759 -1;4\
    6831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13663 B15744.123;26899 B15744.154;31485 B15744.99;29563 B15744.153;34167 B15744.100;33250 B157\
    44.128;39045 B15744.101;36076 B15744.129;40155 B15744.102;38735 B15744.142;39539 B15744.103;39\
    577 B15744.143;40671 B15744.104;44186 B15744.130;44411 B15744.105;44441 B15744.131;44642 B1574\
    4.106;39511 B15744.150;45336 B15744.115;41718 B15744.151;45533 B15744.116;42157 B15744.136;462\
    35 B15744.117;42997 B15744.137;46305 B15744.118;46379 B15744.146;46408 B15744.157;46435 B15744\
    .147;46583 B15744.158;46635 B15744.138;46735 B15744.121;46759 B15744.139;46831 B15744.122"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13661 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-81587) 8388608, degreeTerms% "13661 1;1366\
    2 -1;36796 -1;38544 -1;38600 -1;44945 -1;37394 -1;41588 -1;41607 -1;45369 -1;39499 -1;4163\
    7 -1;45296 -1;45483 -1;42145 -1;42953 -1;46199 -1;46271 -1;39511 -1;45336 -1;41718 -1;4553\
    3 -1;42157 -1;46235 -1;42997 -1;46305 -1;46379 -1;46408 -1;46435 -1;46583 -1;46635 -1;4673\
    5 -1;46759 -1;46831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13662 B15744.123;36796 B15744.148;38544 B15744.107;38600 B15744.149;44945 B15744.108;37394 B15\
    744.132;41588 B15744.109;41607 B15744.159;45369 B15744.110;39499 B15744.144;41637 B15744.111;4\
    5296 B15744.145;45483 B15744.112;42145 B15744.134;42953 B15744.113;46199 B15744.160;46271 B157\
    44.114;39511 B15744.150;45336 B15744.115;41718 B15744.151;45533 B15744.116;42157 B15744.136;46\
    235 B15744.117;42997 B15744.137;46305 B15744.118;46379 B15744.146;46408 B15744.157;46435 B1574\
    4.147;46583 B15744.158;46635 B15744.138;46735 B15744.121;46759 B15744.139;46831 B15744.122"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13668 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-659101) 16777216, degreeTerms% "13668 1;13674 -\
    1;23022 -1;23990 -1;29271 -1;33984 -1;29504 -1;34118 -1;36036 -1;40111 -1;31475 -1;34160 -1;39\
    046 -1;40156 -1;39528 -1;40663 -1;44412 -1;44644 -1;38546 -1;44946 -1;41592 -1;45370 -1;41641 \
    -1;45484 -1;42956 -1;46272 -1;45315 -1;45526 -1;46236 -1;46306 -1;46409 -1;46584 -1;46736 -1;4\
    6832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13674 B15744.123;23022 B15744.91;23990 B15744.92;29271 B15744.93;33984 B15744.94;29504 B15744.\
    95;34118 B15744.96;36036 B15744.97;40111 B15744.98;31475 B15744.161;34160 B15744.100;39046 B15\
    744.101;40156 B15744.102;39528 B15744.103;40663 B15744.104;44412 B15744.105;44644 B15744.106;3\
    8546 B15744.107;44946 B15744.108;41592 B15744.109;45370 B15744.110;41641 B15744.111;45484 B157\
    44.112;42956 B15744.113;46272 B15744.114;45315 B15744.162;45526 B15744.116;46236 B15744.117;46\
    306 B15744.118;46409 B15744.119;46584 B15744.120;46736 B15744.121;46832 B15744.122"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13668 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1082011) 33554432, degreeTerms% "13668 1;13\
    673 -1;23056 -1;23990 -1;29323 -1;33984 -1;31501 -1;34118 -1;39088 -1;40111 -1;29545 -1;34\
    160 -1;36078 -1;40156 -1;39570 -1;40663 -1;44442 -1;44644 -1;38602 -1;44946 -1;41615 -1;45\
    370 -1;45299 -1;45484 -1;46202 -1;46272 -1;41703 -1;45526 -1;43000 -1;46306 -1;46427 -1;46\
    584 -1;46760 -1;46832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13673 B15744.123;23056 B15744.152;23990 B15744.92;29323 B15744.125;33984 B15744.94;31501 B1574\
    4.141;34118 B15744.96;39088 B15744.127;40111 B15744.98;29545 B15744.153;34160 B15744.100;3607\
    8 B15744.129;40156 B15744.102;39570 B15744.143;40663 B15744.104;44442 B15744.131;44644 B15744.\
    106;38602 B15744.149;44946 B15744.108;41615 B15744.159;45370 B15744.110;45299 B15744.145;4548\
    4 B15744.112;46202 B15744.160;46272 B15744.114;41703 B15744.151;45526 B15744.116;43000 B15744.\
    137;46306 B15744.118;46427 B15744.147;46584 B15744.120;46760 B15744.139;46832 B15744.122"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13668 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-606239) 33554432, degreeTerms% "13668 1;13672 -\
    1;25926 -1;29271 -1;29323 -1;33984 -1;33248 -1;36036 -1;39088 -1;40111 -1;33253 -1;39046 -1;36\
    078 -1;40156 -1;44187 -1;44412 -1;44442 -1;44644 -1;37403 -1;41592 -1;41615 -1;45370 -1;42154 \
    -1;42956 -1;46202 -1;46272 -1;42160 -1;46236 -1;43000 -1;46306 -1;46636 -1;46736 -1;46760 -1;4\
    6832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13672 B15744.123;25926 B15744.124;29271 B15744.93;29323 B15744.125;33984 B15744.94;33248 B1574\
    4.126;36036 B15744.97;39088 B15744.127;40111 B15744.98;33253 B15744.128;39046 B15744.101;3607\
    8 B15744.129;40156 B15744.102;44187 B15744.130;44412 B15744.105;44442 B15744.131;44644 B15744.\
    106;37403 B15744.132;41592 B15744.109;41615 B15744.159;45370 B15744.110;42154 B15744.134;4295\
    6 B15744.113;46202 B15744.160;46272 B15744.114;42160 B15744.136;46236 B15744.117;43000 B15744.\
    137;46306 B15744.118;46636 B15744.138;46736 B15744.121;46760 B15744.139;46832 B15744.122"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13668 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1046365) 33554432, degreeTerms% "13668 1;13\
    671 -1;26885 -1;29504 -1;31501 -1;34118 -1;33248 -1;36036 -1;39088 -1;40111 -1;38730 -1;39\
    528 -1;39570 -1;40663 -1;44187 -1;44412 -1;44442 -1;44644 -1;39501 -1;41641 -1;45299 -1;45\
    484 -1;42154 -1;42956 -1;46202 -1;46272 -1;46373 -1;46409 -1;46427 -1;46584 -1;46636 -1;46\
    736 -1;46760 -1;46832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13671 B15744.123;26885 B15744.140;29504 B15744.95;31501 B15744.141;34118 B15744.96;33248 B1574\
    4.126;36036 B15744.97;39088 B15744.127;40111 B15744.98;38730 B15744.142;39528 B15744.103;3957\
    0 B15744.143;40663 B15744.104;44187 B15744.130;44412 B15744.105;44442 B15744.131;44644 B15744.\
    106;39501 B15744.144;41641 B15744.111;45299 B15744.145;45484 B15744.112;42154 B15744.134;4295\
    6 B15744.113;46202 B15744.160;46272 B15744.114;46373 B15744.146;46409 B15744.119;46427 B15744.\
    147;46584 B15744.120;46636 B15744.138;46736 B15744.121;46760 B15744.139;46832 B15744.122"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13668 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-344007) 16777216, degreeTerms% "13668 1;13670 -\
    1;26847 -1;31475 -1;29545 -1;34160 -1;33253 -1;39046 -1;36078 -1;40156 -1;38730 -1;39528 -1;39\
    570 -1;40663 -1;44187 -1;44412 -1;44442 -1;44644 -1;39457 -1;45315 -1;41703 -1;45526 -1;42160 \
    -1;46236 -1;43000 -1;46306 -1;46373 -1;46409 -1;46427 -1;46584 -1;46636 -1;46736 -1;46760 -1;4\
    6832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13670 B15744.123;26847 B15744.154;31475 B15744.161;29545 B15744.153;34160 B15744.100;33253 B15\
    744.128;39046 B15744.101;36078 B15744.129;40156 B15744.102;38730 B15744.142;39528 B15744.103;3\
    9570 B15744.143;40663 B15744.104;44187 B15744.130;44412 B15744.105;44442 B15744.131;44644 B157\
    44.106;39457 B15744.150;45315 B15744.162;41703 B15744.151;45526 B15744.116;42160 B15744.136;46\
    236 B15744.117;43000 B15744.137;46306 B15744.118;46373 B15744.146;46409 B15744.119;46427 B1574\
    4.147;46584 B15744.120;46636 B15744.138;46736 B15744.121;46760 B15744.139;46832 B15744.122"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13668 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1525343) 67108864, degreeTerms% "13668 1;13\
    669 -1;36801 -1;38546 -1;38602 -1;44946 -1;37403 -1;41592 -1;41615 -1;45370 -1;39501 -1;41\
    641 -1;45299 -1;45484 -1;42154 -1;42956 -1;46202 -1;46272 -1;39457 -1;45315 -1;41703 -1;45\
    526 -1;42160 -1;46236 -1;43000 -1;46306 -1;46373 -1;46409 -1;46427 -1;46584 -1;46636 -1;46\
    736 -1;46760 -1;46832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13669 B15744.123;36801 B15744.148;38546 B15744.107;38602 B15744.149;44946 B15744.108;37403 B15\
    744.132;41592 B15744.109;41615 B15744.159;45370 B15744.110;39501 B15744.144;41641 B15744.111;4\
    5299 B15744.145;45484 B15744.112;42154 B15744.134;42956 B15744.113;46202 B15744.160;46272 B157\
    44.114;39457 B15744.150;45315 B15744.162;41703 B15744.151;45526 B15744.116;42160 B15744.136;46\
    236 B15744.117;43000 B15744.137;46306 B15744.118;46373 B15744.146;46409 B15744.119;46427 B1574\
    4.147;46584 B15744.120;46636 B15744.138;46736 B15744.121;46760 B15744.139;46832 B15744.122"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13675 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-41771) 4194304, degreeTerms% "13675 1;1368\
    1 -1;23023 -1;23991 -1;29272 -1;33986 -1;29505 -1;34120 -1;36035 -1;40112 -1;31486 -1;3416\
    9 -1;39048 -1;40158 -1;39541 -1;40673 -1;44413 -1;44645 -1;38533 -1;44934 -1;41589 -1;4537\
    1 -1;41638 -1;45485 -1;42954 -1;46273 -1;45338 -1;45534 -1;46237 -1;46307 -1;46410 -1;4658\
    5 -1;46737 -1;46833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13681 B15744.123;23023 B15744.91;23991 B15744.92;29272 B15744.93;33986 B15744.94;29505 B15744.\
    95;34120 B15744.96;36035 B15744.97;40112 B15744.98;31486 B15744.161;34169 B15744.100;39048 B15\
    744.101;40158 B15744.102;39541 B15744.103;40673 B15744.104;44413 B15744.105;44645 B15744.106;3\
    8533 B15744.107;44934 B15744.108;41589 B15744.109;45371 B15744.110;41638 B15744.111;45485 B157\
    44.112;42954 B15744.113;46273 B15744.114;45338 B15744.162;45534 B15744.116;46237 B15744.117;46\
    307 B15744.118;46410 B15744.157;46585 B15744.158;46737 B15744.121;46833 B15744.122"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13675 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1390029) 67108864, degreeTerms% "13675 1;13\
    680 -1;23057 -1;23991 -1;29324 -1;33986 -1;31502 -1;34120 -1;39089 -1;40112 -1;29564 -1;34\
    169 -1;36080 -1;40158 -1;39578 -1;40673 -1;44443 -1;44645 -1;38585 -1;44934 -1;41613 -1;45\
    371 -1;45298 -1;45485 -1;46201 -1;46273 -1;41720 -1;45534 -1;43003 -1;46307 -1;46436 -1;46\
    585 -1;46761 -1;46833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13680 B15744.123;23057 B15744.152;23991 B15744.92;29324 B15744.125;33986 B15744.94;31502 B1574\
    4.141;34120 B15744.96;39089 B15744.127;40112 B15744.98;29564 B15744.153;34169 B15744.100;3608\
    0 B15744.129;40158 B15744.102;39578 B15744.143;40673 B15744.104;44443 B15744.131;44645 B15744.\
    106;38585 B15744.149;44934 B15744.108;41613 B15744.159;45371 B15744.110;45298 B15744.145;4548\
    5 B15744.112;46201 B15744.160;46273 B15744.114;41720 B15744.151;45534 B15744.116;43003 B15744.\
    137;46307 B15744.118;46436 B15744.147;46585 B15744.158;46761 B15744.139;46833 B15744.122"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13675 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-88773) 16777216, degreeTerms% "13675 1;13679 -\
    1;25927 -1;29272 -1;29324 -1;33986 -1;33247 -1;36035 -1;39089 -1;40112 -1;33259 -1;39048 -1;36\
    080 -1;40158 -1;44188 -1;44413 -1;44443 -1;44645 -1;37399 -1;41589 -1;41613 -1;45371 -1;42152 \
    -1;42954 -1;46201 -1;46273 -1;42166 -1;46237 -1;43003 -1;46307 -1;46637 -1;46737 -1;46761 -1;4\
    6833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13679 B15744.123;25927 B15744.124;29272 B15744.93;29324 B15744.125;33986 B15744.94;33247 B1574\
    4.126;36035 B15744.97;39089 B15744.127;40112 B15744.98;33259 B15744.128;39048 B15744.101;3608\
    0 B15744.129;40158 B15744.102;44188 B15744.130;44413 B15744.105;44443 B15744.131;44645 B15744.\
    106;37399 B15744.132;41589 B15744.109;41613 B15744.159;45371 B15744.110;42152 B15744.134;4295\
    4 B15744.113;46201 B15744.160;46273 B15744.114;42166 B15744.136;46237 B15744.117;43003 B15744.\
    137;46307 B15744.118;46637 B15744.138;46737 B15744.121;46761 B15744.139;46833 B15744.122"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13675 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-62405) 8388608, degreeTerms% "13675 1;1367\
    8 -1;26886 -1;29505 -1;31502 -1;34120 -1;33247 -1;36035 -1;39089 -1;40112 -1;38736 -1;3954\
    1 -1;39578 -1;40673 -1;44188 -1;44413 -1;44443 -1;44645 -1;39481 -1;41638 -1;45298 -1;4548\
    5 -1;42152 -1;42954 -1;46201 -1;46273 -1;46380 -1;46410 -1;46436 -1;46585 -1;46637 -1;4673\
    7 -1;46761 -1;46833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13678 B15744.123;26886 B15744.140;29505 B15744.95;31502 B15744.141;34120 B15744.96;33247 B1574\
    4.126;36035 B15744.97;39089 B15744.127;40112 B15744.98;38736 B15744.142;39541 B15744.103;3957\
    8 B15744.143;40673 B15744.104;44188 B15744.130;44413 B15744.105;44443 B15744.131;44645 B15744.\
    106;39481 B15744.144;41638 B15744.111;45298 B15744.145;45485 B15744.112;42152 B15744.134;4295\
    4 B15744.113;46201 B15744.160;46273 B15744.114;46380 B15744.146;46410 B15744.157;46436 B15744.\
    147;46585 B15744.158;46637 B15744.138;46737 B15744.121;46761 B15744.139;46833 B15744.122"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13675 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-53919) 33554432, degreeTerms% "13675 1;13677 -\
    1;26900 -1;31486 -1;29564 -1;34169 -1;33259 -1;39048 -1;36080 -1;40158 -1;38736 -1;39541 -1;39\
    578 -1;40673 -1;44188 -1;44413 -1;44443 -1;44645 -1;39491 -1;45338 -1;41720 -1;45534 -1;42166 \
    -1;46237 -1;43003 -1;46307 -1;46380 -1;46410 -1;46436 -1;46585 -1;46637 -1;46737 -1;46761 -1;4\
    6833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13677 B15744.123;26900 B15744.154;31486 B15744.161;29564 B15744.153;34169 B15744.100;33259 B15\
    744.128;39048 B15744.101;36080 B15744.129;40158 B15744.102;38736 B15744.142;39541 B15744.103;3\
    9578 B15744.143;40673 B15744.104;44188 B15744.130;44413 B15744.105;44443 B15744.131;44645 B157\
    44.106;39491 B15744.150;45338 B15744.162;41720 B15744.151;45534 B15744.116;42166 B15744.136;46\
    237 B15744.117;43003 B15744.137;46307 B15744.118;46380 B15744.146;46410 B15744.157;46436 B1574\
    4.147;46585 B15744.158;46637 B15744.138;46737 B15744.121;46761 B15744.139;46833 B15744.122"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13675 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-193209) 67108864, degreeTerms% "13675 1;13\
    676 -1;36782 -1;38533 -1;38585 -1;44934 -1;37399 -1;41589 -1;41613 -1;45371 -1;39481 -1;41\
    638 -1;45298 -1;45485 -1;42152 -1;42954 -1;46201 -1;46273 -1;39491 -1;45338 -1;41720 -1;45\
    534 -1;42166 -1;46237 -1;43003 -1;46307 -1;46380 -1;46410 -1;46436 -1;46585 -1;46637 -1;46\
    737 -1;46761 -1;46833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13676 B15744.123;36782 B15744.148;38533 B15744.107;38585 B15744.149;44934 B15744.108;37399 B15\
    744.132;41589 B15744.109;41613 B15744.159;45371 B15744.110;39481 B15744.144;41638 B15744.111;4\
    5298 B15744.145;45485 B15744.112;42152 B15744.134;42954 B15744.113;46201 B15744.160;46273 B157\
    44.114;39491 B15744.150;45338 B15744.162;41720 B15744.151;45534 B15744.116;42166 B15744.136;46\
    237 B15744.117;43003 B15744.137;46307 B15744.118;46380 B15744.146;46410 B15744.157;46436 B1574\
    4.147;46585 B15744.158;46637 B15744.138;46737 B15744.121;46761 B15744.139;46833 B15744.122"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13682 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-72467) 16777216, degreeTerms% "13682 1;13686 -\
    1;23025 -1;23992 -1;29274 -1;33987 -1;29511 -1;34122 -2;36038 -1;40113 -2;31487 -1;39049 -1;39\
    543 -1;40674 -1;44414 -1;44646 -1;38551 -1;44947 -1;41590 -1;45372 -1;41646 -1;45488 -2;42958 \
    -1;46275 -2;45304 -1;46204 -1;46415 -1;46589 -1;46738 -1;46834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13686 B15744.90;23025 B15744.91;23992 B15744.92;29274 B15744.93;33987 B15744.94;29511 B15744.9\
    5;34122 B15744.96;36038 B15744.97;40113 B15744.98;31487 B15744.99;34122 B15744.100;39049 B1574\
    4.101;40113 B15744.102;39543 B15744.103;40674 B15744.104;44414 B15744.105;44646 B15744.106;385\
    51 B15744.107;44947 B15744.108;41590 B15744.155;45372 B15744.110;41646 B15744.111;45488 B15744\
    .112;42958 B15744.113;46275 B15744.114;45304 B15744.115;45488 B15744.116;46204 B15744.163;4627\
    5 B15744.118;46415 B15744.157;46589 B15744.158;46738 B15744.121;46834 B15744.122"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13682 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-72467) 16777216, degreeTerms% "13682 1;13686 -\
    1;23025 -1;23992 -1;29274 -1;33987 -1;31487 -1;34122 -2;39049 -1;40113 -2;29511 -1;36038 -1;39\
    543 -1;40674 -1;44414 -1;44646 -1;38551 -1;44947 -1;41590 -1;45372 -1;45304 -1;45488 -2;46204 \
    -1;46275 -2;41646 -1;42958 -1;46415 -1;46589 -1;46738 -1;46834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13686 B15744.90;23025 B15744.91;23992 B15744.92;29274 B15744.93;33987 B15744.94;29511 B15744.9\
    5;34122 B15744.96;36038 B15744.97;40113 B15744.98;31487 B15744.99;34122 B15744.100;39049 B1574\
    4.101;40113 B15744.102;39543 B15744.103;40674 B15744.104;44414 B15744.105;44646 B15744.106;385\
    51 B15744.107;44947 B15744.108;41590 B15744.155;45372 B15744.110;41646 B15744.111;45488 B15744\
    .112;42958 B15744.113;46275 B15744.114;45304 B15744.115;45488 B15744.116;46204 B15744.163;4627\
    5 B15744.118;46415 B15744.157;46589 B15744.158;46738 B15744.121;46834 B15744.122"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15920
end
end

/- ENReplay.Batches.Degree.B0249 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15936


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13682 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1013639) 67108864, degreeTerms% "13682 1;13685 \
    -1;25921 -1;29274 -2;33987 -1;33240 -2;36038 -2;39049 -2;40113 -2;44189 -1;44414 -2;44646 -1;3\
    7396 -1;41590 -2;45372 -1;42146 -2;42958 -2;46204 -2;46275 -2;46638 -1;46738 -2;46834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13685 B15936.0;25921 B15936.1;29274 B15936.2;29274 B15936.3;33987 B15936.4;33240 B15936.5;3603\
    8 B15936.6;39049 B15936.7;40113 B15936.8;33240 B15936.9;39049 B15936.10;36038 B15936.11;40113 \
    B15936.12;44189 B15936.13;44414 B15936.14;44414 B15936.15;44646 B15936.16;37396 B15936.17;4159\
    0 B15936.18;41590 B15936.19;45372 B15936.20;42146 B15936.21;42958 B15936.22;46204 B15936.23;46\
    275 B15936.24;42146 B15936.25;46204 B15936.26;42958 B15936.27;46275 B15936.28;46638 B15936.29;\
    46738 B15936.30;46738 B15936.31;46834 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13682 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (5177) 67108864, degreeTerms% "13682 1;13684 \
    -1;26887 -1;29511 -1;31487 -1;34122 -1;33240 -1;36038 -1;39049 -1;40113 -1;38737 -1;39543 \
    -2;40674 -1;44189 -1;44414 -2;44646 -1;39502 -1;41646 -1;45304 -1;45488 -1;42146 -1;42958 \
    -1;46204 -1;46275 -1;46381 -1;46415 -2;46589 -1;46638 -1;46738 -2;46834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13684 B15936.33;26887 B15936.34;29511 B15936.35;31487 B15936.36;34122 B15936.37;33240 B15\
      936.5;36038 B15936.6;39049 B15936.7;40113 B15936.8;38737 B15936.38;39543 B15936.39;3954\
      3 B15936.40;40674 B15936.41;44189 B15936.13;44414 B15936.14;44414 B15936.15;44646 B15936\
      .16;39502 B15936.42;41646 B15936.43;45304 B15936.44;45488 B15936.45;42146 B15936.21;4295\
      8 B15936.22;46204 B15936.23;46275 B15936.24;46381 B15936.46;46415 B15936.47;46415 B15936\
      .48;46589 B15936.49;46638 B15936.29;46738 B15936.30;46738 B15936.31;46834 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13682 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (5177) 67108864, degreeTerms% "13682 1;13684 \
    -1;26887 -1;31487 -1;29511 -1;34122 -1;33240 -1;39049 -1;36038 -1;40113 -1;38737 -1;39543 \
    -2;40674 -1;44189 -1;44414 -2;44646 -1;39502 -1;45304 -1;41646 -1;45488 -1;42146 -1;46204 \
    -1;42958 -1;46275 -1;46381 -1;46415 -2;46589 -1;46638 -1;46738 -2;46834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13684 B15936.33;26887 B15936.34;29511 B15936.35;31487 B15936.36;34122 B15936.37;33240 B15\
      936.5;36038 B15936.6;39049 B15936.7;40113 B15936.8;38737 B15936.38;39543 B15936.39;3954\
      3 B15936.40;40674 B15936.41;44189 B15936.13;44414 B15936.14;44414 B15936.15;44646 B15936\
      .16;39502 B15936.42;41646 B15936.43;45304 B15936.44;45488 B15936.45;42146 B15936.21;4295\
      8 B15936.22;46204 B15936.23;46275 B15936.24;46381 B15936.46;46415 B15936.47;46415 B15936\
      .48;46589 B15936.49;46638 B15936.29;46738 B15936.30;46738 B15936.31;46834 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13682 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-304801) 16777216, degreeTerms% "13682 1;13683 -\
    1;36798 -1;38551 -2;44947 -1;37396 -1;41590 -2;45372 -1;39502 -2;41646 -2;45304 -2;45488 -2;42\
    146 -2;42958 -2;46204 -2;46275 -2;46381 -1;46415 -2;46589 -1;46638 -1;46738 -2;46834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13683 B15936.0;36798 B15936.50;38551 B15936.51;38551 B15936.52;44947 B15936.53;37396 B159\
      36.17;41590 B15936.18;41590 B15936.19;45372 B15936.20;39502 B15936.42;41646 B15936.43;45\
      304 B15936.44;45488 B15936.45;42146 B15936.21;42958 B15936.22;46204 B15936.23;46275 B159\
      36.24;39502 B15936.54;45304 B15936.55;41646 B15936.56;45488 B15936.57;42146 B15936.25;46\
      204 B15936.26;42958 B15936.27;46275 B15936.28;46381 B15936.46;46415 B15936.47;46415 B159\
      36.48;46589 B15936.49;46638 B15936.29;46738 B15936.30;46738 B15936.31;46834 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13687 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-699407) 67108864, degreeTerms% "13687 1;13693 -\
    1;23026 -1;23993 -1;29278 -1;33988 -1;29507 -1;34121 -1;36040 -1;40114 -1;31488 -1;34133 -1;39\
    050 -1;40136 -1;39542 -1;40666 -1;44415 -1;44648 -1;38553 -1;44948 -1;41593 -1;45373 -1;41643 \
    -1;45487 -1;42960 -1;46276 -1;45331 -1;45499 -1;46216 -1;46284 -1;46414 -1;46587 -1;46739 -1;4\
    6835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13693 B15936.0;23026 B15936.58;23993 B15936.59;29278 B15936.2;33988 B15936.4;29507 B15936\
      .35;34121 B15936.37;36040 B15936.6;40114 B15936.8;31488 B15936.60;34133 B15936.61;39050 \
      B15936.10;40136 B15936.12;39542 B15936.39;40666 B15936.62;44415 B15936.14;44648 B15936.1\
      6;38553 B15936.51;44948 B15936.53;41593 B15936.63;45373 B15936.20;41643 B15936.43;45487 \
      B15936.45;42960 B15936.22;46276 B15936.24;45331 B15936.55;45499 B15936.57;46216 B15936.6\
      4;46284 B15936.28;46414 B15936.47;46587 B15936.65;46739 B15936.30;46835 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13687 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-186025) 16777216, degreeTerms% "13687 1;13692 -\
    1;23034 -1;23993 -1;29295 -1;33988 -1;31481 -1;34121 -1;39060 -1;40114 -1;29521 -1;34133 -1;36\
    063 -1;40136 -1;39532 -1;40666 -1;44424 -1;44648 -1;38570 -1;44948 -1;41611 -1;45373 -1;45301 \
    -1;45487 -1;46207 -1;46276 -1;41688 -1;45499 -1;42986 -1;46284 -1;46412 -1;46587 -1;46746 -1;4\
    6835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13692 B15936.0;23034 B15936.66;23993 B15936.59;29295 B15936.3;33988 B15936.4;31481 B15936\
      .67;34121 B15936.37;39060 B15936.7;40114 B15936.8;29521 B15936.68;34133 B15936.61;36063 \
      B15936.11;40136 B15936.12;39532 B15936.40;40666 B15936.62;44424 B15936.15;44648 B15936.1\
      6;38570 B15936.52;44948 B15936.53;41611 B15936.19;45373 B15936.20;45301 B15936.44;45487 \
      B15936.45;46207 B15936.23;46276 B15936.24;41688 B15936.56;45499 B15936.57;42986 B15936.2\
      7;46284 B15936.28;46412 B15936.69;46587 B15936.65;46746 B15936.31;46835 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13687 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-140971) 33554432, degreeTerms% "13687 1;13691 -\
    1;25928 -1;29278 -1;29295 -1;33988 -1;33243 -1;36040 -1;39060 -1;40114 -1;33258 -1;39050 -1;36\
    063 -1;40136 -1;44190 -1;44415 -1;44424 -1;44648 -1;37404 -1;41593 -1;41611 -1;45373 -1;42149 \
    -1;42960 -1;46207 -1;46276 -1;42165 -1;46216 -1;42986 -1;46284 -1;46639 -1;46739 -1;46746 -1;4\
    6835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13691 B15936.0;25928 B15936.1;29278 B15936.2;29295 B15936.3;33988 B15936.4;33243 B15936.5;3604\
    0 B15936.6;39060 B15936.7;40114 B15936.8;33258 B15936.9;39050 B15936.10;36063 B15936.11;40136 \
    B15936.12;44190 B15936.13;44415 B15936.14;44424 B15936.15;44648 B15936.16;37404 B15936.17;4159\
    3 B15936.63;41611 B15936.19;45373 B15936.20;42149 B15936.21;42960 B15936.22;46207 B15936.23;46\
    276 B15936.24;42165 B15936.25;46216 B15936.64;42986 B15936.27;46284 B15936.28;46639 B15936.29;\
    46739 B15936.30;46746 B15936.31;46835 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13687 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-503985) 33554432, degreeTerms% "13687 1;13690 -\
    1;26844 -1;29507 -1;31481 -1;34121 -1;33243 -1;36040 -1;39060 -1;40114 -1;38733 -1;39542 -1;39\
    532 -1;40666 -1;44190 -1;44415 -1;44424 -1;44648 -1;39454 -1;41643 -1;45301 -1;45487 -1;42149 \
    -1;42960 -1;46207 -1;46276 -1;46376 -1;46414 -1;46412 -1;46587 -1;46639 -1;46739 -1;46746 -1;4\
    6835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13690 B15936.0;26844 B15936.34;29507 B15936.35;31481 B15936.67;34121 B15936.37;33243 B159\
      36.5;36040 B15936.6;39060 B15936.7;40114 B15936.8;38733 B15936.70;39542 B15936.39;39532 \
      B15936.40;40666 B15936.62;44190 B15936.13;44415 B15936.14;44424 B15936.15;44648 B15936.1\
      6;39454 B15936.42;41643 B15936.43;45301 B15936.44;45487 B15936.45;42149 B15936.21;42960 \
      B15936.22;46207 B15936.23;46276 B15936.24;46376 B15936.71;46414 B15936.47;46412 B15936.6\
      9;46587 B15936.65;46639 B15936.29;46739 B15936.30;46746 B15936.31;46835 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13687 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-813239) 67108864, degreeTerms% "13687 1;13689 -\
    1;26892 -1;31488 -1;29521 -1;34133 -1;33258 -1;39050 -1;36063 -1;40136 -1;38733 -1;39542 -1;39\
    532 -1;40666 -1;44190 -1;44415 -1;44424 -1;44648 -1;39509 -1;45331 -1;41688 -1;45499 -1;42165 \
    -1;46216 -1;42986 -1;46284 -1;46376 -1;46414 -1;46412 -1;46587 -1;46639 -1;46739 -1;46746 -1;4\
    6835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13689 B15936.0;26892 B15936.72;31488 B15936.60;29521 B15936.68;34133 B15936.61;33258 B15936.9;\
    39050 B15936.10;36063 B15936.11;40136 B15936.12;38733 B15936.70;39542 B15936.39;39532 B15936.4\
    0;40666 B15936.62;44190 B15936.13;44415 B15936.14;44424 B15936.15;44648 B15936.16;39509 B15936\
    .54;45331 B15936.55;41688 B15936.56;45499 B15936.57;42165 B15936.25;46216 B15936.64;42986 B159\
    36.27;46284 B15936.28;46376 B15936.71;46414 B15936.47;46412 B15936.69;46587 B15936.65;46639 B1\
    5936.29;46739 B15936.30;46746 B15936.31;46835 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13687 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-742711) 67108864, degreeTerms% "13687 1;13688 -\
    1;36802 -1;38553 -1;38570 -1;44948 -1;37404 -1;41593 -1;41611 -1;45373 -1;39454 -1;41643 -1;45\
    301 -1;45487 -1;42149 -1;42960 -1;46207 -1;46276 -1;39509 -1;45331 -1;41688 -1;45499 -1;42165 \
    -1;46216 -1;42986 -1;46284 -1;46376 -1;46414 -1;46412 -1;46587 -1;46639 -1;46739 -1;46746 -1;4\
    6835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13688 B15936.0;36802 B15936.50;38553 B15936.51;38570 B15936.52;44948 B15936.53;37404 B159\
      36.17;41593 B15936.63;41611 B15936.19;45373 B15936.20;39454 B15936.42;41643 B15936.43;45\
      301 B15936.44;45487 B15936.45;42149 B15936.21;42960 B15936.22;46207 B15936.23;46276 B159\
      36.24;39509 B15936.54;45331 B15936.55;41688 B15936.56;45499 B15936.57;42165 B15936.25;46\
      216 B15936.64;42986 B15936.27;46284 B15936.28;46376 B15936.71;46414 B15936.47;46412 B159\
      36.69;46587 B15936.65;46639 B15936.29;46739 B15936.30;46746 B15936.31;46835 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13694 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-391097) 33554432, degreeTerms% "13694 1;13\
    700 -1;23027 -1;23994 -1;29279 -1;33990 -1;29512 -1;34124 -1;36042 -1;40116 -1;31489 -1;34\
    152 -1;39051 -1;40146 -1;39544 -1;40676 -1;44416 -1;44649 -1;38548 -1;44938 -1;41593 -1;45\
    374 -1;41648 -1;45489 -1;42962 -1;46277 -1;45324 -1;45509 -1;46216 -1;46292 -1;46416 -1;46\
    590 -1;46740 -1;46836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13700 B15936.0;23027 B15936.58;23994 B15936.59;29279 B15936.2;33990 B15936.4;29512 B15936\
      .35;34124 B15936.37;36042 B15936.6;40116 B15936.8;31489 B15936.60;34152 B15936.61;39051 \
      B15936.10;40146 B15936.12;39544 B15936.39;40676 B15936.41;44416 B15936.14;44649 B15936.1\
      6;38548 B15936.51;44938 B15936.73;41593 B15936.18;45374 B15936.20;41648 B15936.43;45489 \
      B15936.45;42962 B15936.22;46277 B15936.24;45324 B15936.55;45509 B15936.57;46216 B15936.2\
      6;46292 B15936.28;46416 B15936.47;46590 B15936.49;46740 B15936.30;46836 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13694 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-625637) 67108864, degreeTerms% "13694 1;13\
    699 -1;23042 -1;23994 -1;29304 -1;33990 -1;31496 -1;34124 -1;39079 -1;40116 -1;29530 -1;34\
    152 -1;36055 -1;40146 -1;39562 -1;40676 -1;44434 -1;44649 -1;38540 -1;44938 -1;41600 -1;45\
    374 -1;45307 -1;45489 -1;46211 -1;46277 -1;41658 -1;45509 -1;42967 -1;46292 -1;46422 -1;46\
    590 -1;46753 -1;46836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13699 B15936.0;23042 B15936.66;23994 B15936.59;29304 B15936.3;33990 B15936.4;31496 B15936\
      .67;34124 B15936.37;39079 B15936.7;40116 B15936.8;29530 B15936.68;34152 B15936.61;36055 \
      B15936.11;40146 B15936.12;39562 B15936.40;40676 B15936.41;44434 B15936.15;44649 B15936.1\
      6;38540 B15936.52;44938 B15936.73;41600 B15936.74;45374 B15936.20;45307 B15936.44;45489 \
      B15936.45;46211 B15936.23;46277 B15936.24;41658 B15936.56;45509 B15936.57;42967 B15936.2\
      7;46292 B15936.28;46422 B15936.69;46590 B15936.49;46753 B15936.31;46836 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13694 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-591467) 67108864, degreeTerms% "13694 1;13\
    698 -1;25929 -1;29279 -1;29304 -1;33990 -1;33249 -1;36042 -1;39079 -1;40116 -1;33257 -1;39\
    051 -1;36055 -1;40146 -1;44191 -1;44416 -1;44434 -1;44649 -1;37400 -1;41593 -1;41600 -1;45\
    374 -1;42155 -1;42962 -1;46211 -1;46277 -1;42163 -1;46216 -1;42967 -1;46292 -1;46640 -1;46\
    740 -1;46753 -1;46836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13698 B15936.0;25929 B15936.1;29279 B15936.2;29304 B15936.3;33990 B15936.4;33249 B15936.5;3604\
    2 B15936.6;39079 B15936.7;40116 B15936.8;33257 B15936.9;39051 B15936.10;36055 B15936.11;40146 \
    B15936.12;44191 B15936.13;44416 B15936.14;44434 B15936.15;44649 B15936.16;37400 B15936.17;4159\
    3 B15936.18;41600 B15936.74;45374 B15936.20;42155 B15936.21;42962 B15936.22;46211 B15936.23;46\
    277 B15936.24;42163 B15936.25;46216 B15936.26;42967 B15936.27;46292 B15936.28;46640 B15936.29;\
    46740 B15936.30;46753 B15936.31;46836 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13694 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-149105) 8388608, degreeTerms% "13694 1;13697 -\
    1;26888 -1;29512 -1;31496 -1;34124 -1;33249 -1;36042 -1;39079 -1;40116 -1;38738 -1;39544 -1;39\
    562 -1;40676 -1;44191 -1;44416 -1;44434 -1;44649 -1;39488 -1;41648 -1;45307 -1;45489 -1;42155 \
    -1;42962 -1;46211 -1;46277 -1;46382 -1;46416 -1;46422 -1;46590 -1;46640 -1;46740 -1;46753 -1;4\
    6836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13697 B15936.0;26888 B15936.34;29512 B15936.35;31496 B15936.67;34124 B15936.37;33249 B159\
      36.5;36042 B15936.6;39079 B15936.7;40116 B15936.8;38738 B15936.38;39544 B15936.39;39562 \
      B15936.40;40676 B15936.41;44191 B15936.13;44416 B15936.14;44434 B15936.15;44649 B15936.1\
      6;39488 B15936.42;41648 B15936.43;45307 B15936.44;45489 B15936.45;42155 B15936.21;42962 \
      B15936.22;46211 B15936.23;46277 B15936.24;46382 B15936.46;46416 B15936.47;46422 B15936.6\
      9;46590 B15936.49;46640 B15936.29;46740 B15936.30;46753 B15936.31;46836 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13694 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-916189) 67108864, degreeTerms% "13694 1;13\
    696 -1;26896 -1;31489 -1;29530 -1;34152 -1;33257 -1;39051 -1;36055 -1;40146 -1;38738 -1;39\
    544 -1;39562 -1;40676 -1;44191 -1;44416 -1;44434 -1;44649 -1;39484 -1;45324 -1;41658 -1;45\
    509 -1;42163 -1;46216 -1;42967 -1;46292 -1;46382 -1;46416 -1;46422 -1;46590 -1;46640 -1;46\
    740 -1;46753 -1;46836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13696 B15936.0;26896 B15936.72;31489 B15936.60;29530 B15936.68;34152 B15936.61;33257 B15936.9;\
    39051 B15936.10;36055 B15936.11;40146 B15936.12;38738 B15936.38;39544 B15936.39;39562 B15936.4\
    0;40676 B15936.41;44191 B15936.13;44416 B15936.14;44434 B15936.15;44649 B15936.16;39484 B15936\
    .54;45324 B15936.55;41658 B15936.56;45509 B15936.57;42163 B15936.25;46216 B15936.26;42967 B159\
    36.27;46292 B15936.28;46382 B15936.46;46416 B15936.47;46422 B15936.69;46590 B15936.49;46640 B1\
    5936.29;46740 B15936.30;46753 B15936.31;46836 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13694 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-236647) 16777216, degreeTerms% "13694 1;13\
    695 -1;36784 -1;38548 -1;38540 -1;44938 -1;37400 -1;41593 -1;41600 -1;45374 -1;39488 -1;41\
    648 -1;45307 -1;45489 -1;42155 -1;42962 -1;46211 -1;46277 -1;39484 -1;45324 -1;41658 -1;45\
    509 -1;42163 -1;46216 -1;42967 -1;46292 -1;46382 -1;46416 -1;46422 -1;46590 -1;46640 -1;46\
    740 -1;46753 -1;46836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13695 B15936.0;36784 B15936.75;38548 B15936.51;38540 B15936.52;44938 B15936.73;37400 B159\
      36.17;41593 B15936.18;41600 B15936.74;45374 B15936.20;39488 B15936.42;41648 B15936.43;45\
      307 B15936.44;45489 B15936.45;42155 B15936.21;42962 B15936.22;46211 B15936.23;46277 B159\
      36.24;39484 B15936.54;45324 B15936.55;41658 B15936.56;45509 B15936.57;42163 B15936.25;46\
      216 B15936.26;42967 B15936.27;46292 B15936.28;46382 B15936.46;46416 B15936.47;46422 B159\
      36.69;46590 B15936.49;46640 B15936.29;46740 B15936.30;46753 B15936.31;46836 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15952


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13701 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-724333) 67108864, degreeTerms% "13701 1;13707 -\
    1;23028 -1;23995 -1;29275 -1;33991 -1;29508 -1;34125 -1;36037 -1;40117 -1;31490 -1;34173 -1;39\
    053 -1;40161 -1;39546 -1;40678 -1;44417 -1;44651 -1;38550 -1;44950 -1;41589 -1;45377 -1;41642 \
    -1;45492 -1;42957 -1;46278 -1;45337 -1;45539 -1;46237 -1;46312 -1;46417 -1;46591 -1;46741 -1;4\
    6837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13707 B15936.0;23028 B15936.58;23995 B15936.59;29275 B15936.2;33991 B15936.4;29508 B15936\
      .35;34125 B15936.37;36037 B15936.6;40117 B15936.8;31490 B15936.60;34173 B15936.61;39053 \
      B15936.10;40161 B15936.12;39546 B15936.39;40678 B15936.41;44417 B15936.14;44651 B15936.1\
      6;38550 B15936.51;44950 B15936.53;41589 B15936.18;45377 B15936.20;41642 B15936.43;45492 \
      B15936.45;42957 B15936.22;46278 B15936.24;45337 B15936.55;45539 B15936.57;46237 B15936.2\
      6;46312 B15936.28;46417 B15936.47;46591 B15936.49;46741 B15936.30;46837 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13701 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-359093) 33554432, degreeTerms% "13701 1;13706 -\
    1;23059 -1;23995 -1;29321 -1;33991 -1;31503 -1;34125 -1;39090 -1;40117 -1;29565 -1;34173 -1;36\
    077 -1;40161 -1;39582 -1;40678 -1;44445 -1;44651 -1;38601 -1;44950 -1;41608 -1;45377 -1;45300 \
    -1;45492 -1;46203 -1;46278 -1;41719 -1;45539 -1;42999 -1;46312 -1;46441 -1;46591 -1;46763 -1;4\
    6837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13706 B15936.0;23059 B15936.66;23995 B15936.59;29321 B15936.3;33991 B15936.4;31503 B15936\
      .36;34125 B15936.37;39090 B15936.7;40117 B15936.8;29565 B15936.68;34173 B15936.61;36077 \
      B15936.11;40161 B15936.12;39582 B15936.40;40678 B15936.41;44445 B15936.15;44651 B15936.1\
      6;38601 B15936.52;44950 B15936.53;41608 B15936.19;45377 B15936.20;45300 B15936.44;45492 \
      B15936.45;46203 B15936.23;46278 B15936.24;41719 B15936.56;45539 B15936.57;42999 B15936.2\
      7;46312 B15936.28;46441 B15936.69;46591 B15936.49;46763 B15936.31;46837 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13701 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-733025) 67108864, degreeTerms% "13701 1;13705 -\
    1;25922 -1;29275 -1;29321 -1;33991 -1;33228 -1;36037 -1;39090 -1;40117 -1;33251 -1;39053 -1;36\
    077 -1;40161 -1;44192 -1;44417 -1;44445 -1;44651 -1;37395 -1;41589 -1;41608 -1;45377 -1;42133 \
    -1;42957 -1;46203 -1;46278 -1;42159 -1;46237 -1;42999 -1;46312 -1;46641 -1;46741 -1;46763 -1;4\
    6837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13705 B15936.0;25922 B15936.1;29275 B15936.2;29321 B15936.3;33991 B15936.4;33228 B15936.5;3603\
    7 B15936.6;39090 B15936.7;40117 B15936.8;33251 B15936.9;39053 B15936.10;36077 B15936.11;40161 \
    B15936.12;44192 B15936.13;44417 B15936.14;44445 B15936.15;44651 B15936.16;37395 B15936.17;4158\
    9 B15936.18;41608 B15936.19;45377 B15936.20;42133 B15936.21;42957 B15936.22;46203 B15936.23;46\
    278 B15936.24;42159 B15936.25;46237 B15936.26;42999 B15936.27;46312 B15936.28;46641 B15936.29;\
    46741 B15936.30;46763 B15936.31;46837 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13701 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-716355) 67108864, degreeTerms% "13701 1;13704 -\
    1;26854 -1;29508 -1;31503 -1;34125 -1;33228 -1;36037 -1;39090 -1;40117 -1;38739 -1;39546 -1;39\
    582 -1;40678 -1;44192 -1;44417 -1;44445 -1;44651 -1;39443 -1;41642 -1;45300 -1;45492 -1;42133 \
    -1;42957 -1;46203 -1;46278 -1;46386 -1;46417 -1;46441 -1;46591 -1;46641 -1;46741 -1;46763 -1;4\
    6837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13704 B15936.0;26854 B15936.34;29508 B15936.35;31503 B15936.36;34125 B15936.37;33228 B159\
      36.5;36037 B15936.6;39090 B15936.7;40117 B15936.8;38739 B15936.38;39546 B15936.39;39582 \
      B15936.40;40678 B15936.41;44192 B15936.13;44417 B15936.14;44445 B15936.15;44651 B15936.1\
      6;39443 B15936.42;41642 B15936.43;45300 B15936.44;45492 B15936.45;42133 B15936.21;42957 \
      B15936.22;46203 B15936.23;46278 B15936.24;46386 B15936.46;46417 B15936.47;46441 B15936.6\
      9;46591 B15936.49;46641 B15936.29;46741 B15936.30;46763 B15936.31;46837 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13701 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-100547) 8388608, degreeTerms% "13701 1;1370\
    3 -1;26901 -1;31490 -1;29565 -1;34173 -1;33251 -1;39053 -1;36077 -1;40161 -1;38739 -1;3954\
    6 -1;39582 -1;40678 -1;44192 -1;44417 -1;44445 -1;44651 -1;39512 -1;45337 -1;41719 -1;4553\
    9 -1;42159 -1;46237 -1;42999 -1;46312 -1;46386 -1;46417 -1;46441 -1;46591 -1;46641 -1;4674\
    1 -1;46763 -1;46837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13703 B15936.0;26901 B15936.72;31490 B15936.60;29565 B15936.68;34173 B15936.61;33251 B15936.9;\
    39053 B15936.10;36077 B15936.11;40161 B15936.12;38739 B15936.38;39546 B15936.39;39582 B15936.4\
    0;40678 B15936.41;44192 B15936.13;44417 B15936.14;44445 B15936.15;44651 B15936.16;39512 B15936\
    .54;45337 B15936.55;41719 B15936.56;45539 B15936.57;42159 B15936.25;46237 B15936.26;42999 B159\
    36.27;46312 B15936.28;46386 B15936.46;46417 B15936.47;46441 B15936.69;46591 B15936.49;46641 B1\
    5936.29;46741 B15936.30;46763 B15936.31;46837 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13701 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-211425) 16777216, degreeTerms% "13701 1;13702 -\
    1;36797 -1;38550 -1;38601 -1;44950 -1;37395 -1;41589 -1;41608 -1;45377 -1;39443 -1;41642 -1;45\
    300 -1;45492 -1;42133 -1;42957 -1;46203 -1;46278 -1;39512 -1;45337 -1;41719 -1;45539 -1;42159 \
    -1;46237 -1;42999 -1;46312 -1;46386 -1;46417 -1;46441 -1;46591 -1;46641 -1;46741 -1;46763 -1;4\
    6837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13702 B15936.0;36797 B15936.50;38550 B15936.51;38601 B15936.52;44950 B15936.53;37395 B159\
      36.17;41589 B15936.18;41608 B15936.19;45377 B15936.20;39443 B15936.42;41642 B15936.43;45\
      300 B15936.44;45492 B15936.45;42133 B15936.21;42957 B15936.22;46203 B15936.23;46278 B159\
      36.24;39512 B15936.54;45337 B15936.55;41719 B15936.56;45539 B15936.57;42159 B15936.25;46\
      237 B15936.26;42999 B15936.27;46312 B15936.28;46386 B15936.46;46417 B15936.47;46441 B159\
      36.69;46591 B15936.49;46641 B15936.29;46741 B15936.30;46763 B15936.31;46837 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13708 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-404339) 33554432, degreeTerms% "13708 1;13714 -\
    1;23029 -1;23996 -1;29276 -1;33992 -1;29513 -1;34128 -1;36039 -1;40119 -1;31487 -1;34170 -1;39\
    052 -1;40159 -1;39548 -1;40680 -1;44418 -1;44652 -1;38552 -1;44951 -1;41591 -1;45378 -1;41647 \
    -1;45494 -1;42959 -1;46279 -1;45304 -1;45537 -1;46226 -1;46311 -1;46419 -1;46593 -1;46742 -1;4\
    6838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13714 B15936.0;23029 B15936.58;23996 B15936.59;29276 B15936.2;33992 B15936.4;29513 B15936\
      .35;34128 B15936.37;36039 B15936.6;40119 B15936.8;31487 B15936.76;34170 B15936.61;39052 \
      B15936.10;40159 B15936.12;39548 B15936.39;40680 B15936.41;44418 B15936.14;44652 B15936.1\
      6;38552 B15936.51;44951 B15936.53;41591 B15936.18;45378 B15936.20;41647 B15936.43;45494 \
      B15936.45;42959 B15936.22;46279 B15936.24;45304 B15936.77;45537 B15936.57;46226 B15936.2\
      6;46311 B15936.28;46419 B15936.47;46593 B15936.49;46742 B15936.30;46838 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13708 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-453985) 33554432, degreeTerms% "13708 1;13713 -\
    1;23058 -1;23996 -1;29320 -1;33992 -1;31506 -1;34128 -1;39091 -1;40119 -1;29551 -1;34170 -1;36\
    071 -1;40159 -1;39580 -1;40680 -1;44444 -1;44652 -1;38596 -1;44951 -1;41596 -1;45378 -1;45305 \
    -1;45494 -1;46206 -1;46279 -1;41696 -1;45537 -1;42992 -1;46311 -1;46440 -1;46593 -1;46762 -1;4\
    6838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13713 B15936.0;23058 B15936.66;23996 B15936.59;29320 B15936.3;33992 B15936.4;31506 B15936\
      .36;34128 B15936.37;39091 B15936.7;40119 B15936.8;29551 B15936.68;34170 B15936.61;36071 \
      B15936.11;40159 B15936.12;39580 B15936.40;40680 B15936.41;44444 B15936.15;44652 B15936.1\
      6;38596 B15936.52;44951 B15936.53;41596 B15936.19;45378 B15936.20;45305 B15936.44;45494 \
      B15936.45;46206 B15936.23;46279 B15936.24;41696 B15936.56;45537 B15936.57;42992 B15936.2\
      7;46311 B15936.28;46440 B15936.69;46593 B15936.49;46762 B15936.31;46838 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13708 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-707459) 33554432, degreeTerms% "13708 1;13712 -\
    1;25923 -1;29276 -1;29320 -1;33992 -1;33241 -1;36039 -1;39091 -1;40119 -1;33229 -1;39052 -1;36\
    071 -1;40159 -1;44193 -1;44418 -1;44444 -1;44652 -1;37397 -1;41591 -1;41596 -1;45378 -1;42148 \
    -1;42959 -1;46206 -1;46279 -1;42134 -1;46226 -1;42992 -1;46311 -1;46642 -1;46742 -1;46762 -1;4\
    6838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13712 B15936.0;25923 B15936.1;29276 B15936.2;29320 B15936.3;33992 B15936.4;33241 B15936.5;3603\
    9 B15936.6;39091 B15936.7;40119 B15936.8;33229 B15936.9;39052 B15936.10;36071 B15936.11;40159 \
    B15936.12;44193 B15936.13;44418 B15936.14;44444 B15936.15;44652 B15936.16;37397 B15936.17;4159\
    1 B15936.18;41596 B15936.19;45378 B15936.20;42148 B15936.21;42959 B15936.22;46206 B15936.23;46\
    279 B15936.24;42134 B15936.25;46226 B15936.26;42992 B15936.27;46311 B15936.28;46642 B15936.29;\
    46742 B15936.30;46762 B15936.31;46838 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13708 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-252991) 33554432, degreeTerms% "13708 1;13711 -\
    1;26889 -1;29513 -1;31506 -1;34128 -1;33241 -1;36039 -1;39091 -1;40119 -1;38741 -1;39548 -1;39\
    580 -1;40680 -1;44193 -1;44418 -1;44444 -1;44652 -1;39503 -1;41647 -1;45305 -1;45494 -1;42148 \
    -1;42959 -1;46206 -1;46279 -1;46387 -1;46419 -1;46440 -1;46593 -1;46642 -1;46742 -1;46762 -1;4\
    6838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13711 B15936.0;26889 B15936.34;29513 B15936.35;31506 B15936.36;34128 B15936.37;33241 B159\
      36.5;36039 B15936.6;39091 B15936.7;40119 B15936.8;38741 B15936.38;39548 B15936.39;39580 \
      B15936.40;40680 B15936.41;44193 B15936.13;44418 B15936.14;44444 B15936.15;44652 B15936.1\
      6;39503 B15936.42;41647 B15936.43;45305 B15936.44;45494 B15936.45;42148 B15936.21;42959 \
      B15936.22;46206 B15936.23;46279 B15936.24;46387 B15936.46;46419 B15936.47;46440 B15936.6\
      9;46593 B15936.49;46642 B15936.29;46742 B15936.30;46762 B15936.31;46838 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13708 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-465571) 67108864, degreeTerms% "13708 1;13\
    710 -1;26857 -1;31487 -1;29551 -1;34170 -1;33229 -1;39052 -1;36071 -1;40159 -1;38741 -1;39\
    548 -1;39580 -1;40680 -1;44193 -1;44418 -1;44444 -1;44652 -1;39446 -1;45304 -1;41696 -1;45\
    537 -1;42134 -1;46226 -1;42992 -1;46311 -1;46387 -1;46419 -1;46440 -1;46593 -1;46642 -1;46\
    742 -1;46762 -1;46838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13710 B15936.0;26857 B15936.72;31487 B15936.76;29551 B15936.68;34170 B15936.61;33229 B15936.9;\
    39052 B15936.10;36071 B15936.11;40159 B15936.12;38741 B15936.38;39548 B15936.39;39580 B15936.4\
    0;40680 B15936.41;44193 B15936.13;44418 B15936.14;44444 B15936.15;44652 B15936.16;39446 B15936\
    .54;45304 B15936.77;41696 B15936.56;45537 B15936.57;42134 B15936.25;46226 B15936.26;42992 B159\
    36.27;46311 B15936.28;46387 B15936.46;46419 B15936.47;46440 B15936.69;46593 B15936.49;46642 B1\
    5936.29;46742 B15936.30;46762 B15936.31;46838 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13708 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1240065) 67108864, degreeTerms% "13708 1;1\
    3709 -1;36799 -1;38552 -1;38596 -1;44951 -1;37397 -1;41591 -1;41596 -1;45378 -1;39503 -1;4\
    1647 -1;45305 -1;45494 -1;42148 -1;42959 -1;46206 -1;46279 -1;39446 -1;45304 -1;41696 -1;4\
    5537 -1;42134 -1;46226 -1;42992 -1;46311 -1;46387 -1;46419 -1;46440 -1;46593 -1;46642 -1;4\
    6742 -1;46762 -1;46838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13709 B15936.0;36799 B15936.50;38552 B15936.51;38596 B15936.52;44951 B15936.53;37397 B159\
      36.17;41591 B15936.18;41596 B15936.19;45378 B15936.20;39503 B15936.42;41647 B15936.43;45\
      305 B15936.44;45494 B15936.45;42148 B15936.21;42959 B15936.22;46206 B15936.23;46279 B159\
      36.24;39446 B15936.54;45304 B15936.77;41696 B15936.56;45537 B15936.57;42134 B15936.25;46\
      226 B15936.26;42992 B15936.27;46311 B15936.28;46387 B15936.46;46419 B15936.47;46440 B159\
      36.69;46593 B15936.49;46642 B15936.29;46742 B15936.30;46762 B15936.31;46838 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13715 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (483187) 33554432, degreeTerms% "13715 1;13721 -\
    1;23030 -1;23997 -1;29280 -1;33994 -1;29509 -1;34126 -1;36041 -1;40121 -1;31488 -1;34171 -1;39\
    055 -1;40163 -1;39545 -1;40677 -1;44419 -1;44655 -1;38554 -1;44952 -1;41594 -1;45379 -1;41645 \
    -1;45493 -1;42961 -1;46280 -1;45331 -1;45538 -1;46239 -1;46313 -1;46418 -1;46592 -1;46743 -1;4\
    6839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13721 B15936.0;23030 B15936.58;23997 B15936.59;29280 B15936.2;33994 B15936.4;29509 B15936\
      .35;34126 B15936.37;36041 B15936.6;40121 B15936.8;31488 B15936.76;34171 B15936.61;39055 \
      B15936.10;40163 B15936.12;39545 B15936.39;40677 B15936.41;44419 B15936.14;44655 B15936.1\
      6;38554 B15936.51;44952 B15936.53;41594 B15936.63;45379 B15936.20;41645 B15936.43;45493 \
      B15936.45;42961 B15936.22;46280 B15936.24;45331 B15936.77;45538 B15936.57;46239 B15936.2\
      6;46313 B15936.28;46418 B15936.47;46592 B15936.49;46743 B15936.30;46839 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13715 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1266685) 67108864, degreeTerms% "13715 1;1\
    3720 -1;23060 -1;23997 -1;29325 -1;33994 -1;31504 -1;34126 -1;39093 -1;40121 -1;29556 -1;3\
    4171 -1;36079 -1;40163 -1;39579 -1;40677 -1;44446 -1;44655 -1;38603 -1;44952 -1;41616 -1;4\
    5379 -1;45303 -1;45493 -1;46209 -1;46280 -1;41714 -1;45538 -1;43002 -1;46313 -1;46439 -1;4\
    6592 -1;46764 -1;46839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13720 B15936.0;23060 B15936.66;23997 B15936.59;29325 B15936.3;33994 B15936.4;31504 B15936\
      .36;34126 B15936.37;39093 B15936.7;40121 B15936.8;29556 B15936.68;34171 B15936.61;36079 \
      B15936.11;40163 B15936.12;39579 B15936.40;40677 B15936.41;44446 B15936.15;44655 B15936.1\
      6;38603 B15936.52;44952 B15936.53;41616 B15936.19;45379 B15936.20;45303 B15936.44;45493 \
      B15936.45;46209 B15936.23;46280 B15936.24;41714 B15936.56;45538 B15936.57;43002 B15936.2\
      7;46313 B15936.28;46439 B15936.69;46592 B15936.49;46764 B15936.31;46839 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13715 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (618341) 67108864, degreeTerms% "13715 1;13719 -\
    1;25930 -1;29280 -1;29325 -1;33994 -1;33244 -1;36041 -1;39093 -1;40121 -1;33254 -1;39055 -1;36\
    079 -1;40163 -1;44195 -1;44419 -1;44446 -1;44655 -1;37405 -1;41594 -1;41616 -1;45379 -1;42151 \
    -1;42961 -1;46209 -1;46280 -1;42162 -1;46239 -1;43002 -1;46313 -1;46643 -1;46743 -1;46764 -1;4\
    6839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13719 B15936.0;25930 B15936.1;29280 B15936.2;29325 B15936.3;33994 B15936.4;33244 B15936.5;3604\
    1 B15936.6;39093 B15936.7;40121 B15936.8;33254 B15936.9;39055 B15936.10;36079 B15936.11;40163 \
    B15936.12;44195 B15936.13;44419 B15936.14;44446 B15936.15;44655 B15936.16;37405 B15936.17;4159\
    4 B15936.63;41616 B15936.19;45379 B15936.20;42151 B15936.21;42961 B15936.22;46209 B15936.23;46\
    280 B15936.24;42162 B15936.25;46239 B15936.26;43002 B15936.27;46313 B15936.28;46643 B15936.29;\
    46743 B15936.30;46764 B15936.31;46839 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13715 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (14679) 4194304, degreeTerms% "13715 1;1371\
    8 -1;26863 -1;29509 -1;31504 -1;34126 -1;33244 -1;36041 -1;39093 -1;40121 -1;38727 -1;3954\
    5 -1;39579 -1;40677 -1;44195 -1;44419 -1;44446 -1;44655 -1;39464 -1;41645 -1;45303 -1;4549\
    3 -1;42151 -1;42961 -1;46209 -1;46280 -1;46371 -1;46418 -1;46439 -1;46592 -1;46643 -1;4674\
    3 -1;46764 -1;46839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13718 B15936.0;26863 B15936.34;29509 B15936.35;31504 B15936.36;34126 B15936.37;33244 B159\
      36.5;36041 B15936.6;39093 B15936.7;40121 B15936.8;38727 B15936.78;39545 B15936.39;39579 \
      B15936.40;40677 B15936.41;44195 B15936.13;44419 B15936.14;44446 B15936.15;44655 B15936.1\
      6;39464 B15936.42;41645 B15936.43;45303 B15936.44;45493 B15936.45;42151 B15936.21;42961 \
      B15936.22;46209 B15936.23;46280 B15936.24;46371 B15936.79;46418 B15936.47;46439 B15936.6\
      9;46592 B15936.49;46643 B15936.29;46743 B15936.30;46764 B15936.31;46839 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15968


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13715 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (414231) 67108864, degreeTerms% "13715 1;1371\
    7 -1;26866 -1;31488 -1;29556 -1;34171 -1;33254 -1;39055 -1;36079 -1;40163 -1;38727 -1;3954\
    5 -1;39579 -1;40677 -1;44195 -1;44419 -1;44446 -1;44655 -1;39467 -1;45331 -1;41714 -1;4553\
    8 -1;42162 -1;46239 -1;43002 -1;46313 -1;46371 -1;46418 -1;46439 -1;46592 -1;46643 -1;4674\
    3 -1;46764 -1;46839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13717 B15936.0;26866 B15936.72;31488 B15936.76;29556 B15936.68;34171 B15936.61;33254 B15936.9;\
    39055 B15936.10;36079 B15936.11;40163 B15936.12;38727 B15936.78;39545 B15936.39;39579 B15936.4\
    0;40677 B15936.41;44195 B15936.13;44419 B15936.14;44446 B15936.15;44655 B15936.16;39467 B15936\
    .54;45331 B15936.77;41714 B15936.56;45538 B15936.57;42162 B15936.25;46239 B15936.26;43002 B159\
    36.27;46313 B15936.28;46371 B15936.79;46418 B15936.47;46439 B15936.69;46592 B15936.49;46643 B1\
    5936.29;46743 B15936.30;46764 B15936.31;46839 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13715 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (970661) 67108864, degreeTerms% "13715 1;1371\
    6 -1;36803 -1;38554 -1;38603 -1;44952 -1;37405 -1;41594 -1;41616 -1;45379 -1;39464 -1;4164\
    5 -1;45303 -1;45493 -1;42151 -1;42961 -1;46209 -1;46280 -1;39467 -1;45331 -1;41714 -1;4553\
    8 -1;42162 -1;46239 -1;43002 -1;46313 -1;46371 -1;46418 -1;46439 -1;46592 -1;46643 -1;4674\
    3 -1;46764 -1;46839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13716 B15936.0;36803 B15936.50;38554 B15936.51;38603 B15936.52;44952 B15936.53;37405 B159\
      36.17;41594 B15936.63;41616 B15936.19;45379 B15936.20;39464 B15936.42;41645 B15936.43;45\
      303 B15936.44;45493 B15936.45;42151 B15936.21;42961 B15936.22;46209 B15936.23;46280 B159\
      36.24;39467 B15936.54;45331 B15936.77;41714 B15936.56;45538 B15936.57;42162 B15936.25;46\
      239 B15936.26;43002 B15936.27;46313 B15936.28;46371 B15936.79;46418 B15936.47;46439 B159\
      36.69;46592 B15936.49;46643 B15936.29;46743 B15936.30;46764 B15936.31;46839 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13722 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-708525) 33554432, degreeTerms% "13722 1;13728 -\
    1;23031 -1;23998 -1;29292 -1;33995 -1;29514 -1;34129 -1;36060 -1;40134 -1;31473 -1;34159 -1;39\
    057 -1;40164 -1;39527 -1;40662 -1;44421 -1;44656 -1;38565 -1;44953 -1;41625 -1;45380 -1;41683 \
    -1;45495 -1;42984 -1;46281 -1;45309 -1;45525 -1;46240 -1;46314 -1;46408 -1;46583 -1;46744 -1;4\
    6840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13728 B15936.0;23031 B15936.58;23998 B15936.59;29292 B15936.2;33995 B15936.4;29514 B15936\
      .35;34129 B15936.37;36060 B15936.6;40134 B15936.8;31473 B15936.76;34159 B15936.61;39057 \
      B15936.10;40164 B15936.12;39527 B15936.39;40662 B15936.41;44421 B15936.14;44656 B15936.1\
      6;38565 B15936.51;44953 B15936.53;41625 B15936.63;45380 B15936.20;41683 B15936.43;45495 \
      B15936.45;42984 B15936.22;46281 B15936.24;45309 B15936.77;45525 B15936.57;46240 B15936.6\
      4;46314 B15936.28;46408 B15936.80;46583 B15936.81;46744 B15936.30;46840 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13722 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-68505) 4194304, degreeTerms% "13722 1;1372\
    7 -1;23061 -1;23998 -1;29341 -1;33995 -1;31507 -1;34129 -1;39095 -1;40134 -1;29541 -1;3415\
    9 -1;36087 -1;40164 -1;39569 -1;40662 -1;44448 -1;44656 -1;38607 -1;44953 -1;41631 -1;4538\
    0 -1;45329 -1;45495 -1;46213 -1;46281 -1;41700 -1;45525 -1;43009 -1;46314 -1;46426 -1;4658\
    3 -1;46765 -1;46840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13727 B15936.0;23061 B15936.66;23998 B15936.59;29341 B15936.3;33995 B15936.4;31507 B15936\
      .36;34129 B15936.37;39095 B15936.7;40134 B15936.8;29541 B15936.68;34159 B15936.61;36087 \
      B15936.11;40164 B15936.12;39569 B15936.40;40662 B15936.41;44448 B15936.15;44656 B15936.1\
      6;38607 B15936.52;44953 B15936.53;41631 B15936.74;45380 B15936.20;45329 B15936.44;45495 \
      B15936.45;46213 B15936.82;46281 B15936.24;41700 B15936.56;45525 B15936.57;43009 B15936.2\
      7;46314 B15936.28;46426 B15936.69;46583 B15936.81;46765 B15936.31;46840 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13722 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-48159) 4194304, degreeTerms% "13722 1;1372\
    6 -1;25949 -1;29292 -1;29341 -1;33995 -1;33302 -1;36060 -1;39095 -1;40134 -1;33277 -1;3905\
    7 -1;36087 -1;40164 -1;44198 -1;44421 -1;44448 -1;44656 -1;37436 -1;41625 -1;41631 -1;4538\
    0 -1;42217 -1;42984 -1;46213 -1;46281 -1;42187 -1;46240 -1;43009 -1;46314 -1;46644 -1;4674\
    4 -1;46765 -1;46840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13726 B15936.0;25949 B15936.1;29292 B15936.2;29341 B15936.3;33995 B15936.4;33302 B15936.5;3606\
    0 B15936.6;39095 B15936.7;40134 B15936.8;33277 B15936.9;39057 B15936.10;36087 B15936.11;40164 \
    B15936.12;44198 B15936.13;44421 B15936.14;44448 B15936.15;44656 B15936.16;37436 B15936.17;4162\
    5 B15936.63;41631 B15936.74;45380 B15936.20;42217 B15936.21;42984 B15936.22;46213 B15936.82;46\
    281 B15936.24;42187 B15936.25;46240 B15936.64;43009 B15936.27;46314 B15936.28;46644 B15936.29;\
    46744 B15936.30;46765 B15936.31;46840 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13722 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1014187) 67108864, degreeTerms% "13722 1;13\
    725 -1;26890 -1;29514 -1;31507 -1;34129 -1;33302 -1;36060 -1;39095 -1;40134 -1;38729 -1;39\
    527 -1;39569 -1;40662 -1;44198 -1;44421 -1;44448 -1;44656 -1;39508 -1;41683 -1;45329 -1;45\
    495 -1;42217 -1;42984 -1;46213 -1;46281 -1;46372 -1;46408 -1;46426 -1;46583 -1;46644 -1;46\
    744 -1;46765 -1;46840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13725 B15936.0;26890 B15936.34;29514 B15936.35;31507 B15936.36;34129 B15936.37;33302 B159\
      36.5;36060 B15936.6;39095 B15936.7;40134 B15936.8;38729 B15936.38;39527 B15936.39;39569 \
      B15936.40;40662 B15936.41;44198 B15936.13;44421 B15936.14;44448 B15936.15;44656 B15936.1\
      6;39508 B15936.42;41683 B15936.43;45329 B15936.44;45495 B15936.45;42217 B15936.21;42984 \
      B15936.22;46213 B15936.82;46281 B15936.24;46372 B15936.46;46408 B15936.80;46426 B15936.6\
      9;46583 B15936.81;46644 B15936.29;46744 B15936.30;46765 B15936.31;46840 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13722 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-854235) 67108864, degreeTerms% "13722 1;13724 -\
    1;26839 -1;31473 -1;29541 -1;34159 -1;33277 -1;39057 -1;36087 -1;40164 -1;38729 -1;39527 -1;39\
    569 -1;40662 -1;44198 -1;44421 -1;44448 -1;44656 -1;39448 -1;45309 -1;41700 -1;45525 -1;42187 \
    -1;46240 -1;43009 -1;46314 -1;46372 -1;46408 -1;46426 -1;46583 -1;46644 -1;46744 -1;46765 -1;4\
    6840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13724 B15936.0;26839 B15936.72;31473 B15936.76;29541 B15936.68;34159 B15936.61;33277 B15936.9;\
    39057 B15936.10;36087 B15936.11;40164 B15936.12;38729 B15936.38;39527 B15936.39;39569 B15936.4\
    0;40662 B15936.41;44198 B15936.13;44421 B15936.14;44448 B15936.15;44656 B15936.16;39448 B15936\
    .54;45309 B15936.77;41700 B15936.56;45525 B15936.57;42187 B15936.25;46240 B15936.64;43009 B159\
    36.27;46314 B15936.28;46372 B15936.46;46408 B15936.80;46426 B15936.69;46583 B15936.81;46644 B1\
    5936.29;46744 B15936.30;46765 B15936.31;46840 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13722 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-996541) 67108864, degreeTerms% "13722 1;13723 -\
    1;36813 -1;38565 -1;38607 -1;44953 -1;37436 -1;41625 -1;41631 -1;45380 -1;39508 -1;41683 -1;45\
    329 -1;45495 -1;42217 -1;42984 -1;46213 -1;46281 -1;39448 -1;45309 -1;41700 -1;45525 -1;42187 \
    -1;46240 -1;43009 -1;46314 -1;46372 -1;46408 -1;46426 -1;46583 -1;46644 -1;46744 -1;46765 -1;4\
    6840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13723 B15936.0;36813 B15936.50;38565 B15936.51;38607 B15936.52;44953 B15936.53;37436 B159\
      36.17;41625 B15936.63;41631 B15936.74;45380 B15936.20;39508 B15936.42;41683 B15936.43;45\
      329 B15936.44;45495 B15936.45;42217 B15936.21;42984 B15936.22;46213 B15936.82;46281 B159\
      36.24;39448 B15936.54;45309 B15936.77;41700 B15936.56;45525 B15936.57;42187 B15936.25;46\
      240 B15936.64;43009 B15936.27;46314 B15936.28;46372 B15936.46;46408 B15936.80;46426 B159\
      36.69;46583 B15936.81;46644 B15936.29;46744 B15936.30;46765 B15936.31;46840 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13729 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-719393) 67108864, degreeTerms% "13729 1;13735 -\
    1;23032 -1;23999 -1;29293 -1;33997 -1;29515 -1;34131 -1;36053 -1;40135 -1;31476 -1;34162 -1;39\
    059 -1;40166 -1;39530 -1;40664 -1;44423 -1;44657 -1;38535 -1;44935 -1;41598 -1;45381 -1;41653 \
    -1;45496 -1;42965 -1;46282 -1;45317 -1;45527 -1;46241 -1;46315 -1;46410 -1;46585 -1;46745 -1;4\
    6841 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13735 B15936.0;23032 B15936.58;23999 B15936.59;29293 B15936.2;33997 B15936.4;29515 B15936\
      .35;34131 B15936.37;36053 B15936.6;40135 B15936.8;31476 B15936.76;34162 B15936.61;39059 \
      B15936.10;40166 B15936.12;39530 B15936.39;40664 B15936.41;44423 B15936.14;44657 B15936.1\
      6;38535 B15936.51;44935 B15936.53;41598 B15936.63;45381 B15936.20;41653 B15936.43;45496 \
      B15936.45;42965 B15936.22;46282 B15936.24;45317 B15936.77;45527 B15936.57;46241 B15936.6\
      4;46315 B15936.28;46410 B15936.80;46585 B15936.81;46745 B15936.30;46841 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13729 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-265549) 67108864, degreeTerms% "13729 1;13734 -\
    1;23062 -1;23999 -1;29342 -1;33997 -1;31508 -1;34131 -1;39096 -1;40135 -1;29546 -1;34162 -1;36\
    089 -1;40166 -1;39571 -1;40664 -1;44449 -1;44657 -1;38587 -1;44935 -1;41633 -1;45381 -1;45321 \
    -1;45496 -1;46214 -1;46282 -1;41705 -1;45527 -1;43012 -1;46315 -1;46428 -1;46585 -1;46766 -1;4\
    6841 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13734 B15936.0;23062 B15936.66;23999 B15936.59;29342 B15936.3;33997 B15936.4;31508 B15936\
      .36;34131 B15936.37;39096 B15936.7;40135 B15936.8;29546 B15936.68;34162 B15936.61;36089 \
      B15936.11;40166 B15936.12;39571 B15936.40;40664 B15936.41;44449 B15936.15;44657 B15936.1\
      6;38587 B15936.52;44935 B15936.53;41633 B15936.74;45381 B15936.20;45321 B15936.44;45496 \
      B15936.45;46214 B15936.82;46282 B15936.24;41705 B15936.56;45527 B15936.57;43012 B15936.2\
      7;46315 B15936.28;46428 B15936.69;46585 B15936.81;46766 B15936.31;46841 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13729 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-121737) 67108864, degreeTerms% "13729 1;13\
    733 -1;25950 -1;29293 -1;29342 -1;33997 -1;33300 -1;36053 -1;39096 -1;40135 -1;33283 -1;39\
    059 -1;36089 -1;40166 -1;44199 -1;44423 -1;44449 -1;44657 -1;37426 -1;41598 -1;41633 -1;45\
    381 -1;42210 -1;42965 -1;46214 -1;46282 -1;42193 -1;46241 -1;43012 -1;46315 -1;46645 -1;46\
    745 -1;46766 -1;46841 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13733 B15936.0;25950 B15936.1;29293 B15936.2;29342 B15936.3;33997 B15936.4;33300 B15936.5;3605\
    3 B15936.6;39096 B15936.7;40135 B15936.8;33283 B15936.9;39059 B15936.10;36089 B15936.11;40166 \
    B15936.12;44199 B15936.13;44423 B15936.14;44449 B15936.15;44657 B15936.16;37426 B15936.17;4159\
    8 B15936.63;41633 B15936.74;45381 B15936.20;42210 B15936.21;42965 B15936.22;46214 B15936.82;46\
    282 B15936.24;42193 B15936.25;46241 B15936.64;43012 B15936.27;46315 B15936.28;46645 B15936.29;\
    46745 B15936.30;46766 B15936.31;46841 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13729 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1048843) 67108864, degreeTerms% "13729 1;1\
    3732 -1;26891 -1;29515 -1;31508 -1;34131 -1;33300 -1;36053 -1;39096 -1;40135 -1;38731 -1;3\
    9530 -1;39571 -1;40664 -1;44199 -1;44423 -1;44449 -1;44657 -1;39483 -1;41653 -1;45321 -1;4\
    5496 -1;42210 -1;42965 -1;46214 -1;46282 -1;46374 -1;46410 -1;46428 -1;46585 -1;46645 -1;4\
    6745 -1;46766 -1;46841 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13732 B15936.0;26891 B15936.34;29515 B15936.35;31508 B15936.36;34131 B15936.37;33300 B159\
      36.5;36053 B15936.6;39096 B15936.7;40135 B15936.8;38731 B15936.38;39530 B15936.39;39571 \
      B15936.40;40664 B15936.41;44199 B15936.13;44423 B15936.14;44449 B15936.15;44657 B15936.1\
      6;39483 B15936.42;41653 B15936.43;45321 B15936.44;45496 B15936.45;42210 B15936.21;42965 \
      B15936.22;46214 B15936.82;46282 B15936.24;46374 B15936.46;46410 B15936.80;46428 B15936.6\
      9;46585 B15936.81;46645 B15936.29;46745 B15936.30;46766 B15936.31;46841 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13729 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-93665) 33554432, degreeTerms% "13729 1;13731 -\
    1;26848 -1;31476 -1;29546 -1;34162 -1;33283 -1;39059 -1;36089 -1;40166 -1;38731 -1;39530 -1;39\
    571 -1;40664 -1;44199 -1;44423 -1;44449 -1;44657 -1;39452 -1;45317 -1;41705 -1;45527 -1;42193 \
    -1;46241 -1;43012 -1;46315 -1;46374 -1;46410 -1;46428 -1;46585 -1;46645 -1;46745 -1;46766 -1;4\
    6841 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13731 B15936.0;26848 B15936.72;31476 B15936.76;29546 B15936.68;34162 B15936.61;33283 B15936.9;\
    39059 B15936.10;36089 B15936.11;40166 B15936.12;38731 B15936.38;39530 B15936.39;39571 B15936.4\
    0;40664 B15936.41;44199 B15936.13;44423 B15936.14;44449 B15936.15;44657 B15936.16;39452 B15936\
    .54;45317 B15936.77;41705 B15936.56;45527 B15936.57;42193 B15936.25;46241 B15936.64;43012 B159\
    36.27;46315 B15936.28;46374 B15936.46;46410 B15936.80;46428 B15936.69;46585 B15936.81;46645 B1\
    5936.29;46745 B15936.30;46766 B15936.31;46841 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13729 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-174487) 16777216, degreeTerms% "13729 1;13\
    730 -1;36787 -1;38535 -1;38587 -1;44935 -1;37426 -1;41598 -1;41633 -1;45381 -1;39483 -1;41\
    653 -1;45321 -1;45496 -1;42210 -1;42965 -1;46214 -1;46282 -1;39452 -1;45317 -1;41705 -1;45\
    527 -1;42193 -1;46241 -1;43012 -1;46315 -1;46374 -1;46410 -1;46428 -1;46585 -1;46645 -1;46\
    745 -1;46766 -1;46841 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13730 B15936.0;36787 B15936.50;38535 B15936.51;38587 B15936.52;44935 B15936.53;37426 B159\
      36.17;41598 B15936.63;41633 B15936.74;45381 B15936.20;39483 B15936.42;41653 B15936.43;45\
      321 B15936.44;45496 B15936.45;42210 B15936.21;42965 B15936.22;46214 B15936.82;46282 B159\
      36.24;39452 B15936.54;45317 B15936.77;41705 B15936.56;45527 B15936.57;42193 B15936.25;46\
      241 B15936.64;43012 B15936.27;46315 B15936.28;46374 B15936.46;46410 B15936.80;46428 B159\
      36.69;46585 B15936.81;46645 B15936.29;46745 B15936.30;46766 B15936.31;46841 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13736 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-245559) 33554432, degreeTerms% "13736 1;13740 \
    -1;23035 -1;24000 -1;29299 -1;33998 -1;29517 -1;34132 -2;36066 -1;40137 -2;31482 -1;39061 -1;3\
    9531 -1;40665 -1;44425 -1;44658 -1;38572 -1;44954 -1;41627 -1;45382 -1;41685 -1;45498 -2;4298\
    8 -1;46285 -2;45314 -1;46217 -1;46411 -1;46586 -1;46747 -1;46842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13740 B15936.33;23035 B15936.58;24000 B15936.59;29299 B15936.2;33998 B15936.4;29517 B15936.35;\
    34132 B15936.37;36066 B15936.6;40137 B15936.8;31482 B15936.76;34132 B15936.61;39061 B15936.10;\
    40137 B15936.12;39531 B15936.39;40665 B15936.41;44425 B15936.14;44658 B15936.16;38572 B15936.5\
    1;44954 B15936.53;41627 B15936.63;45382 B15936.20;41685 B15936.43;45498 B15936.45;42988 B15936\
    .22;46285 B15936.24;45314 B15936.77;45498 B15936.57;46217 B15936.64;46285 B15936.28;46411 B159\
    36.80;46586 B15936.81;46747 B15936.30;46842 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13736 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-245559) 33554432, degreeTerms% "13736 1;13740 \
    -1;23035 -1;24000 -1;29299 -1;33998 -1;31482 -1;34132 -2;39061 -1;40137 -2;29517 -1;36066 -1;3\
    9531 -1;40665 -1;44425 -1;44658 -1;38572 -1;44954 -1;41627 -1;45382 -1;45314 -1;45498 -2;4621\
    7 -1;46285 -2;41685 -1;42988 -1;46411 -1;46586 -1;46747 -1;46842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13740 B15936.33;23035 B15936.58;24000 B15936.59;29299 B15936.2;33998 B15936.4;29517 B15936.35;\
    34132 B15936.37;36066 B15936.6;40137 B15936.8;31482 B15936.76;34132 B15936.61;39061 B15936.10;\
    40137 B15936.12;39531 B15936.39;40665 B15936.41;44425 B15936.14;44658 B15936.16;38572 B15936.5\
    1;44954 B15936.53;41627 B15936.63;45382 B15936.20;41685 B15936.43;45498 B15936.45;42988 B15936\
    .22;46285 B15936.24;45314 B15936.77;45498 B15936.57;46217 B15936.64;46285 B15936.28;46411 B159\
    36.80;46586 B15936.81;46747 B15936.30;46842 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15984


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13736 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-277607) 8388608, degreeTerms% "13736 1;1373\
    9 -1;25951 -1;29299 -2;33998 -1;33282 -2;36066 -2;39061 -2;40137 -2;44200 -1;44425 -2;4465\
    8 -1;37437 -1;41627 -2;45382 -1;42192 -2;42988 -2;46217 -2;46285 -2;46646 -1;46747 -2;4684\
    2 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13739 B15936.0;25951 B15936.1;29299 B15936.2;29299 B15936.3;33998 B15936.4;33282 B15936.5;3606\
    6 B15936.6;39061 B15936.7;40137 B15936.8;33282 B15936.9;39061 B15936.10;36066 B15936.11;40137 \
    B15936.12;44200 B15936.13;44425 B15936.14;44425 B15936.15;44658 B15936.16;37437 B15936.17;4162\
    7 B15936.63;41627 B15936.74;45382 B15936.20;42192 B15936.21;42988 B15936.22;46217 B15936.82;46\
    285 B15936.24;42192 B15936.25;46217 B15936.64;42988 B15936.27;46285 B15936.28;46646 B15936.29;\
    46747 B15936.30;46747 B15936.31;46842 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13736 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-541359) 67108864, degreeTerms% "13736 1;13738 -\
    1;26845 -1;29517 -1;31482 -1;34132 -1;33282 -1;36066 -1;39061 -1;40137 -1;38732 -1;39531 -2;40\
    665 -1;44200 -1;44425 -2;44658 -1;39456 -1;41685 -1;45314 -1;45498 -1;42192 -1;42988 -1;46217 \
    -1;46285 -1;46375 -1;46411 -2;46586 -1;46646 -1;46747 -2;46842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13738 B15936.33;26845 B15936.34;29517 B15936.35;31482 B15936.67;34132 B15936.37;33282 B15\
      936.5;36066 B15936.6;39061 B15936.7;40137 B15936.8;38732 B15936.38;39531 B15936.39;3953\
      1 B15936.40;40665 B15936.41;44200 B15936.13;44425 B15936.14;44425 B15936.15;44658 B15936\
      .16;39456 B15936.42;41685 B15936.43;45314 B15936.83;45498 B15936.45;42192 B15936.21;4298\
      8 B15936.22;46217 B15936.82;46285 B15936.24;46375 B15936.46;46411 B15936.80;46411 B15936\
      .69;46586 B15936.81;46646 B15936.29;46747 B15936.30;46747 B15936.31;46842 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13736 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-541359) 67108864, degreeTerms% "13736 1;13738 -\
    1;26845 -1;31482 -1;29517 -1;34132 -1;33282 -1;39061 -1;36066 -1;40137 -1;38732 -1;39531 -2;40\
    665 -1;44200 -1;44425 -2;44658 -1;39456 -1;45314 -1;41685 -1;45498 -1;42192 -1;46217 -1;42988 \
    -1;46285 -1;46375 -1;46411 -2;46586 -1;46646 -1;46747 -2;46842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13738 B15936.33;26845 B15936.34;29517 B15936.35;31482 B15936.67;34132 B15936.37;33282 B15\
      936.5;36066 B15936.6;39061 B15936.7;40137 B15936.8;38732 B15936.38;39531 B15936.39;3953\
      1 B15936.40;40665 B15936.41;44200 B15936.13;44425 B15936.14;44425 B15936.15;44658 B15936\
      .16;39456 B15936.42;41685 B15936.43;45314 B15936.83;45498 B15936.45;42192 B15936.21;4298\
      8 B15936.22;46217 B15936.82;46285 B15936.24;46375 B15936.46;46411 B15936.80;46411 B15936\
      .69;46586 B15936.81;46646 B15936.29;46747 B15936.30;46747 B15936.31;46842 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13736 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-342759) 33554432, degreeTerms% "13736 1;13737 -\
    1;36814 -1;38572 -2;44954 -1;37437 -1;41627 -2;45382 -1;39456 -2;41685 -2;45314 -2;45498 -2;42\
    192 -2;42988 -2;46217 -2;46285 -2;46375 -1;46411 -2;46586 -1;46646 -1;46747 -2;46842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13737 B15936.0;36814 B15936.50;38572 B15936.51;38572 B15936.52;44954 B15936.53;37437 B159\
      36.17;41627 B15936.63;41627 B15936.74;45382 B15936.20;39456 B15936.42;41685 B15936.43;45\
      314 B15936.83;45498 B15936.45;42192 B15936.21;42988 B15936.22;46217 B15936.82;46285 B159\
      36.24;39456 B15936.54;45314 B15936.77;41685 B15936.56;45498 B15936.57;42192 B15936.25;46\
      217 B15936.64;42988 B15936.27;46285 B15936.28;46375 B15936.46;46411 B15936.80;46411 B159\
      36.69;46586 B15936.81;46646 B15936.29;46747 B15936.30;46747 B15936.31;46842 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13741 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1462555) 67108864, degreeTerms% "13741 1;13\
    747 -1;23036 -1;24001 -1;29300 -1;34000 -1;29522 -1;34135 -1;36069 -1;40139 -1;31483 -1;34\
    151 -1;39062 -1;40147 -1;39533 -1;40667 -1;44426 -1;44659 -1;38567 -1;44939 -1;41629 -1;45\
    383 -1;41690 -1;45500 -1;42990 -1;46286 -1;45313 -1;45508 -1;46219 -1;46293 -1;46413 -1;46\
    588 -1;46748 -1;46843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13747 B15936.0;23036 B15936.58;24001 B15936.59;29300 B15936.2;34000 B15936.4;29522 B15936\
      .35;34135 B15936.37;36069 B15936.6;40139 B15936.8;31483 B15936.76;34151 B15936.61;39062 \
      B15936.10;40147 B15936.12;39533 B15936.39;40667 B15936.41;44426 B15936.14;44659 B15936.1\
      6;38567 B15936.51;44939 B15936.73;41629 B15936.63;45383 B15936.20;41690 B15936.43;45500 \
      B15936.45;42990 B15936.22;46286 B15936.24;45313 B15936.77;45508 B15936.57;46219 B15936.2\
      6;46293 B15936.28;46413 B15936.80;46588 B15936.81;46748 B15936.30;46843 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13741 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-157193) 8388608, degreeTerms% "13741 1;1374\
    6 -1;23043 -1;24001 -1;29308 -1;34000 -1;31497 -1;34135 -1;39080 -1;40139 -1;29526 -1;3415\
    1 -1;36057 -1;40147 -1;39561 -1;40667 -1;44435 -1;44659 -1;38542 -1;44939 -1;41603 -1;4538\
    3 -1;45334 -1;45500 -1;46218 -1;46286 -1;41655 -1;45508 -1;42969 -1;46293 -1;46421 -1;4658\
    8 -1;46754 -1;46843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13746 B15936.0;23043 B15936.66;24001 B15936.59;29308 B15936.3;34000 B15936.4;31497 B15936\
      .67;34135 B15936.37;39080 B15936.7;40139 B15936.8;29526 B15936.68;34151 B15936.61;36057 \
      B15936.11;40147 B15936.12;39561 B15936.40;40667 B15936.41;44435 B15936.15;44659 B15936.1\
      6;38542 B15936.52;44939 B15936.73;41603 B15936.74;45383 B15936.20;45334 B15936.44;45500 \
      B15936.45;46218 B15936.82;46286 B15936.24;41655 B15936.56;45508 B15936.57;42969 B15936.2\
      7;46293 B15936.28;46421 B15936.69;46588 B15936.81;46754 B15936.31;46843 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13741 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1439387) 67108864, degreeTerms% "13741 1;13\
    745 -1;25952 -1;29300 -1;29308 -1;34000 -1;33303 -1;36069 -1;39080 -1;40139 -1;33281 -1;39\
    062 -1;36057 -1;40147 -1;44201 -1;44426 -1;44435 -1;44659 -1;37427 -1;41629 -1;41603 -1;45\
    383 -1;42218 -1;42990 -1;46218 -1;46286 -1;42190 -1;46219 -1;42969 -1;46293 -1;46647 -1;46\
    748 -1;46754 -1;46843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13745 B15936.0;25952 B15936.1;29300 B15936.2;29308 B15936.3;34000 B15936.4;33303 B15936.5;3606\
    9 B15936.6;39080 B15936.7;40139 B15936.8;33281 B15936.9;39062 B15936.10;36057 B15936.11;40147 \
    B15936.12;44201 B15936.13;44426 B15936.14;44435 B15936.15;44659 B15936.16;37427 B15936.84;4162\
    9 B15936.63;41603 B15936.74;45383 B15936.20;42218 B15936.21;42990 B15936.22;46218 B15936.82;46\
    286 B15936.24;42190 B15936.25;46219 B15936.26;42969 B15936.27;46293 B15936.28;46647 B15936.29;\
    46748 B15936.30;46754 B15936.31;46843 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13741 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1283781) 67108864, degreeTerms% "13741 1;13\
    744 -1;26893 -1;29522 -1;31497 -1;34135 -1;33303 -1;36069 -1;39080 -1;40139 -1;38734 -1;39\
    533 -1;39561 -1;40667 -1;44201 -1;44426 -1;44435 -1;44659 -1;39490 -1;41690 -1;45334 -1;45\
    500 -1;42218 -1;42990 -1;46218 -1;46286 -1;46377 -1;46413 -1;46421 -1;46588 -1;46647 -1;46\
    748 -1;46754 -1;46843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13744 B15936.0;26893 B15936.34;29522 B15936.35;31497 B15936.67;34135 B15936.37;33303 B159\
      36.5;36069 B15936.6;39080 B15936.7;40139 B15936.8;38734 B15936.38;39533 B15936.39;39561 \
      B15936.40;40667 B15936.41;44201 B15936.13;44426 B15936.14;44435 B15936.15;44659 B15936.1\
      6;39490 B15936.42;41690 B15936.43;45334 B15936.44;45500 B15936.45;42218 B15936.21;42990 \
      B15936.22;46218 B15936.82;46286 B15936.24;46377 B15936.46;46413 B15936.80;46421 B15936.6\
      9;46588 B15936.81;46647 B15936.29;46748 B15936.30;46754 B15936.31;46843 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13741 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1142143) 67108864, degreeTerms% "13741 1;13\
    743 -1;26846 -1;31483 -1;29526 -1;34151 -1;33281 -1;39062 -1;36057 -1;40147 -1;38734 -1;39\
    533 -1;39561 -1;40667 -1;44201 -1;44426 -1;44435 -1;44659 -1;39451 -1;45313 -1;41655 -1;45\
    508 -1;42190 -1;46219 -1;42969 -1;46293 -1;46377 -1;46413 -1;46421 -1;46588 -1;46647 -1;46\
    748 -1;46754 -1;46843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13743 B15936.0;26846 B15936.72;31483 B15936.76;29526 B15936.68;34151 B15936.61;33281 B15936.9;\
    39062 B15936.10;36057 B15936.11;40147 B15936.12;38734 B15936.38;39533 B15936.39;39561 B15936.4\
    0;40667 B15936.41;44201 B15936.13;44426 B15936.14;44435 B15936.15;44659 B15936.16;39451 B15936\
    .54;45313 B15936.77;41655 B15936.56;45508 B15936.57;42190 B15936.25;46219 B15936.26;42969 B159\
    36.27;46293 B15936.28;46377 B15936.46;46413 B15936.80;46421 B15936.69;46588 B15936.81;46647 B1\
    5936.29;46748 B15936.30;46754 B15936.31;46843 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13741 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-720625) 67108864, degreeTerms% "13741 1;13742 -\
    1;36788 -1;38567 -1;38542 -1;44939 -1;37427 -1;41629 -1;41603 -1;45383 -1;39490 -1;41690 -1;45\
    334 -1;45500 -1;42218 -1;42990 -1;46218 -1;46286 -1;39451 -1;45313 -1;41655 -1;45508 -1;42190 \
    -1;46219 -1;42969 -1;46293 -1;46377 -1;46413 -1;46421 -1;46588 -1;46647 -1;46748 -1;46754 -1;4\
    6843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13742 B15936.0;36788 B15936.75;38567 B15936.51;38542 B15936.52;44939 B15936.73;37427 B159\
      36.84;41629 B15936.63;41603 B15936.74;45383 B15936.20;39490 B15936.42;41690 B15936.43;45\
      334 B15936.44;45500 B15936.45;42218 B15936.21;42990 B15936.22;46218 B15936.82;46286 B159\
      36.24;39451 B15936.54;45313 B15936.77;41655 B15936.56;45508 B15936.57;42190 B15936.25;46\
      219 B15936.26;42969 B15936.27;46293 B15936.28;46377 B15936.46;46413 B15936.80;46421 B159\
      36.69;46588 B15936.81;46647 B15936.29;46748 B15936.30;46754 B15936.31;46843 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13748 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-117701) 8388608, degreeTerms% "13748 1;13754 -\
    1;23037 -1;24002 -1;29296 -1;34001 -1;29518 -1;34136 -1;36062 -1;40140 -1;31484 -1;34166 -1;39\
    064 -1;40169 -1;39535 -1;40669 -1;44427 -1;44661 -1;38569 -1;44956 -1;41601 -1;45386 -1;41684 \
    -1;45503 -1;42985 -1;46287 -1;45316 -1;45532 -1;46245 -1;46319 -1;46418 -1;46592 -1;46749 -1;4\
    6844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13754 B15936.0;23037 B15936.58;24002 B15936.59;29296 B15936.2;34001 B15936.4;29518 B15936\
      .35;34136 B15936.37;36062 B15936.6;40140 B15936.8;31484 B15936.76;34166 B15936.61;39064 \
      B15936.10;40169 B15936.12;39535 B15936.39;40669 B15936.41;44427 B15936.14;44661 B15936.1\
      6;38569 B15936.51;44956 B15936.53;41601 B15936.18;45386 B15936.20;41684 B15936.43;45503 \
      B15936.45;42985 B15936.22;46287 B15936.24;45316 B15936.77;45532 B15936.57;46245 B15936.6\
      4;46319 B15936.28;46418 B15936.80;46592 B15936.81;46749 B15936.30;46844 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13748 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-884195) 33554432, degreeTerms% "13748 1;13\
    753 -1;23064 -1;24002 -1;29334 -1;34001 -1;31504 -1;34136 -1;39097 -1;40140 -1;29547 -1;34\
    166 -1;36083 -1;40169 -1;39575 -1;40669 -1;44451 -1;44661 -1;38605 -1;44956 -1;41623 -1;45\
    386 -1;45303 -1;45503 -1;46222 -1;46287 -1;41704 -1;45532 -1;43006 -1;46319 -1;46434 -1;46\
    592 -1;46768 -1;46844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13753 B15936.0;23064 B15936.66;24002 B15936.59;29334 B15936.3;34001 B15936.4;31504 B15936\
      .67;34136 B15936.37;39097 B15936.7;40140 B15936.8;29547 B15936.68;34166 B15936.61;36083 \
      B15936.11;40169 B15936.12;39575 B15936.40;40669 B15936.41;44451 B15936.15;44661 B15936.1\
      6;38605 B15936.52;44956 B15936.53;41623 B15936.19;45386 B15936.20;45303 B15936.83;45503 \
      B15936.45;46222 B15936.82;46287 B15936.24;41704 B15936.56;45532 B15936.57;43006 B15936.2\
      7;46319 B15936.28;46434 B15936.69;46592 B15936.81;46768 B15936.31;46844 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13748 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-495081) 33554432, degreeTerms% "13748 1;13\
    752 -1;25935 -1;29296 -1;29334 -1;34001 -1;33237 -1;36062 -1;39097 -1;40140 -1;33262 -1;39\
    064 -1;36083 -1;40169 -1;44202 -1;44427 -1;44451 -1;44661 -1;37413 -1;41601 -1;41623 -1;45\
    386 -1;42142 -1;42985 -1;46222 -1;46287 -1;42179 -1;46245 -1;43006 -1;46319 -1;46648 -1;46\
    749 -1;46768 -1;46844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13752 B15936.0;25935 B15936.1;29296 B15936.2;29334 B15936.3;34001 B15936.4;33237 B15936.5;3606\
    2 B15936.6;39097 B15936.7;40140 B15936.8;33262 B15936.9;39064 B15936.10;36083 B15936.11;40169 \
    B15936.12;44202 B15936.13;44427 B15936.14;44451 B15936.15;44661 B15936.16;37413 B15936.17;4160\
    1 B15936.18;41623 B15936.19;45386 B15936.20;42142 B15936.21;42985 B15936.22;46222 B15936.82;46\
    287 B15936.24;42179 B15936.25;46245 B15936.64;43006 B15936.27;46319 B15936.28;46648 B15936.29;\
    46749 B15936.30;46768 B15936.31;46844 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13748 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-906855) 67108864, degreeTerms% "13748 1;13\
    751 -1;26855 -1;29518 -1;31504 -1;34136 -1;33237 -1;36062 -1;39097 -1;40140 -1;38733 -1;39\
    535 -1;39575 -1;40669 -1;44202 -1;44427 -1;44451 -1;44661 -1;39445 -1;41684 -1;45303 -1;45\
    503 -1;42142 -1;42985 -1;46222 -1;46287 -1;46376 -1;46418 -1;46434 -1;46592 -1;46648 -1;46\
    749 -1;46768 -1;46844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13751 B15936.0;26855 B15936.34;29518 B15936.35;31504 B15936.67;34136 B15936.37;33237 B159\
      36.5;36062 B15936.6;39097 B15936.7;40140 B15936.8;38733 B15936.85;39535 B15936.39;39575 \
      B15936.40;40669 B15936.41;44202 B15936.13;44427 B15936.14;44451 B15936.15;44661 B15936.1\
      6;39445 B15936.42;41684 B15936.43;45303 B15936.83;45503 B15936.45;42142 B15936.21;42985 \
      B15936.22;46222 B15936.82;46287 B15936.24;46376 B15936.86;46418 B15936.80;46434 B15936.6\
      9;46592 B15936.81;46648 B15936.29;46749 B15936.30;46768 B15936.31;46844 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13748 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-543537) 33554432, degreeTerms% "13748 1;13\
    750 -1;26849 -1;31484 -1;29547 -1;34166 -1;33262 -1;39064 -1;36083 -1;40169 -1;38733 -1;39\
    535 -1;39575 -1;40669 -1;44202 -1;44427 -1;44451 -1;44661 -1;39458 -1;45316 -1;41704 -1;45\
    532 -1;42179 -1;46245 -1;43006 -1;46319 -1;46376 -1;46418 -1;46434 -1;46592 -1;46648 -1;46\
    749 -1;46768 -1;46844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13750 B15936.0;26849 B15936.72;31484 B15936.76;29547 B15936.68;34166 B15936.61;33262 B15936.9;\
    39064 B15936.10;36083 B15936.11;40169 B15936.12;38733 B15936.85;39535 B15936.39;39575 B15936.4\
    0;40669 B15936.41;44202 B15936.13;44427 B15936.14;44451 B15936.15;44661 B15936.16;39458 B15936\
    .54;45316 B15936.77;41704 B15936.56;45532 B15936.57;42179 B15936.25;46245 B15936.64;43006 B159\
    36.27;46319 B15936.28;46376 B15936.86;46418 B15936.80;46434 B15936.69;46592 B15936.81;46648 B1\
    5936.29;46749 B15936.30;46768 B15936.31;46844 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13748 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-239641) 8388608, degreeTerms% "13748 1;13749 -\
    1;36807 -1;38569 -1;38605 -1;44956 -1;37413 -1;41601 -1;41623 -1;45386 -1;39445 -1;41684 -1;45\
    303 -1;45503 -1;42142 -1;42985 -1;46222 -1;46287 -1;39458 -1;45316 -1;41704 -1;45532 -1;42179 \
    -1;46245 -1;43006 -1;46319 -1;46376 -1;46418 -1;46434 -1;46592 -1;46648 -1;46749 -1;46768 -1;4\
    6844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13749 B15936.0;36807 B15936.50;38569 B15936.51;38605 B15936.52;44956 B15936.53;37413 B159\
      36.17;41601 B15936.18;41623 B15936.19;45386 B15936.20;39445 B15936.42;41684 B15936.43;45\
      303 B15936.83;45503 B15936.45;42142 B15936.21;42985 B15936.22;46222 B15936.82;46287 B159\
      36.24;39458 B15936.54;45316 B15936.77;41704 B15936.56;45532 B15936.57;42179 B15936.25;46\
      245 B15936.64;43006 B15936.27;46319 B15936.28;46376 B15936.86;46418 B15936.80;46434 B159\
      36.69;46592 B15936.81;46648 B15936.29;46749 B15936.30;46768 B15936.31;46844 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15984
end
end

/- ENReplay.Batches.Degree.B0250 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16000


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13755 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-162913) 8388608, degreeTerms% "13755 1;1376\
    1 -1;23038 -1;24003 -1;29297 -1;34002 -1;29523 -1;34139 -1;36064 -1;40142 -1;31478 -1;3416\
    3 -1;39063 -1;40167 -1;39537 -1;40670 -1;44428 -1;44662 -1;38571 -1;44957 -1;41619 -1;4538\
    7 -1;41689 -1;45505 -1;42987 -1;46288 -1;45297 -1;45530 -1;46229 -1;46318 -1;46419 -1;4659\
    3 -1;46750 -1;46845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13761 B15936.0;23038 B15936.58;24003 B15936.59;29297 B15936.2;34002 B15936.4;29523 B15936\
      .35;34139 B15936.37;36064 B15936.6;40142 B15936.8;31478 B15936.76;34163 B15936.61;39063 \
      B15936.10;40167 B15936.12;39537 B15936.39;40670 B15936.41;44428 B15936.14;44662 B15936.1\
      6;38571 B15936.51;44957 B15936.53;41619 B15936.18;45387 B15936.20;41689 B15936.43;45505 \
      B15936.45;42987 B15936.22;46288 B15936.24;45297 B15936.77;45530 B15936.57;46229 B15936.2\
      6;46318 B15936.28;46419 B15936.80;46593 B15936.81;46750 B15936.30;46845 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13755 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-552059) 67108864, degreeTerms% "13755 1;13760 -\
    1;23063 -1;24003 -1;29329 -1;34002 -1;31511 -1;34139 -1;39098 -1;40142 -1;29542 -1;34163 -1;36\
    073 -1;40167 -1;39573 -1;40670 -1;44450 -1;44662 -1;38598 -1;44957 -1;41605 -1;45387 -1;45332 \
    -1;45505 -1;46223 -1;46288 -1;41693 -1;45530 -1;42994 -1;46318 -1;46433 -1;46593 -1;46767 -1;4\
    6845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13760 B15936.0;23063 B15936.66;24003 B15936.59;29329 B15936.3;34002 B15936.4;31511 B15936\
      .36;34139 B15936.37;39098 B15936.7;40142 B15936.8;29542 B15936.68;34163 B15936.61;36073 \
      B15936.11;40167 B15936.12;39573 B15936.40;40670 B15936.41;44450 B15936.15;44662 B15936.1\
      6;38598 B15936.52;44957 B15936.53;41605 B15936.19;45387 B15936.20;45332 B15936.44;45505 \
      B15936.45;46223 B15936.82;46288 B15936.24;41693 B15936.56;45530 B15936.57;42994 B15936.2\
      7;46318 B15936.28;46433 B15936.69;46593 B15936.81;46767 B15936.31;46845 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13755 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-714055) 67108864, degreeTerms% "13755 1;13759 -\
    1;25937 -1;29297 -1;29329 -1;34002 -1;33267 -1;36064 -1;39098 -1;40142 -1;33232 -1;39063 -1;36\
    073 -1;40167 -1;44203 -1;44428 -1;44450 -1;44662 -1;37414 -1;41619 -1;41605 -1;45387 -1;42184 \
    -1;42987 -1;46223 -1;46288 -1;42137 -1;46229 -1;42994 -1;46318 -1;46649 -1;46750 -1;46767 -1;4\
    6845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13759 B15936.0;25937 B15936.87;29297 B15936.2;29329 B15936.3;34002 B15936.4;33267 B15936.5;360\
    64 B15936.6;39098 B15936.7;40142 B15936.8;33232 B15936.9;39063 B15936.10;36073 B15936.11;4016\
    7 B15936.12;44203 B15936.13;44428 B15936.14;44450 B15936.15;44662 B15936.16;37414 B15936.84;41\
    619 B15936.18;41605 B15936.19;45387 B15936.20;42184 B15936.21;42987 B15936.22;46223 B15936.82;\
    46288 B15936.24;42137 B15936.25;46229 B15936.26;42994 B15936.27;46318 B15936.28;46649 B15936.2\
    9;46750 B15936.30;46767 B15936.31;46845 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13755 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-147931) 8388608, degreeTerms% "13755 1;1375\
    8 -1;26894 -1;29523 -1;31511 -1;34139 -1;33267 -1;36064 -1;39098 -1;40142 -1;38730 -1;3953\
    7 -1;39573 -1;40670 -1;44203 -1;44428 -1;44450 -1;44662 -1;39510 -1;41689 -1;45332 -1;4550\
    5 -1;42184 -1;42987 -1;46223 -1;46288 -1;46373 -1;46419 -1;46433 -1;46593 -1;46649 -1;4675\
    0 -1;46767 -1;46845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13758 B15936.0;26894 B15936.34;29523 B15936.35;31511 B15936.36;34139 B15936.37;33267 B159\
      36.5;36064 B15936.6;39098 B15936.7;40142 B15936.8;38730 B15936.85;39537 B15936.39;39573 \
      B15936.40;40670 B15936.41;44203 B15936.13;44428 B15936.14;44450 B15936.15;44662 B15936.1\
      6;39510 B15936.42;41689 B15936.43;45332 B15936.44;45505 B15936.45;42184 B15936.21;42987 \
      B15936.22;46223 B15936.82;46288 B15936.24;46373 B15936.86;46419 B15936.80;46433 B15936.6\
      9;46593 B15936.81;46649 B15936.29;46750 B15936.30;46767 B15936.31;46845 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13755 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-558073) 67108864, degreeTerms% "13755 1;13757 -\
    1;26840 -1;31478 -1;29542 -1;34163 -1;33232 -1;39063 -1;36073 -1;40167 -1;38730 -1;39537 -1;39\
    573 -1;40670 -1;44203 -1;44428 -1;44450 -1;44662 -1;39437 -1;45297 -1;41693 -1;45530 -1;42137 \
    -1;46229 -1;42994 -1;46318 -1;46373 -1;46419 -1;46433 -1;46593 -1;46649 -1;46750 -1;46767 -1;4\
    6845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13757 B15936.0;26840 B15936.72;31478 B15936.76;29542 B15936.68;34163 B15936.61;33232 B15936.9;\
    39063 B15936.10;36073 B15936.11;40167 B15936.12;38730 B15936.85;39537 B15936.39;39573 B15936.4\
    0;40670 B15936.41;44203 B15936.13;44428 B15936.14;44450 B15936.15;44662 B15936.16;39437 B15936\
    .54;45297 B15936.77;41693 B15936.56;45530 B15936.57;42137 B15936.25;46229 B15936.26;42994 B159\
    36.27;46318 B15936.28;46373 B15936.86;46419 B15936.80;46433 B15936.69;46593 B15936.81;46649 B1\
    5936.29;46750 B15936.30;46767 B15936.31;46845 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13755 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-747979) 67108864, degreeTerms% "13755 1;13756 -\
    1;36808 -1;38571 -1;38598 -1;44957 -1;37414 -1;41619 -1;41605 -1;45387 -1;39510 -1;41689 -1;45\
    332 -1;45505 -1;42184 -1;42987 -1;46223 -1;46288 -1;39437 -1;45297 -1;41693 -1;45530 -1;42137 \
    -1;46229 -1;42994 -1;46318 -1;46373 -1;46419 -1;46433 -1;46593 -1;46649 -1;46750 -1;46767 -1;4\
    6845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13756 B15936.0;36808 B15936.75;38571 B15936.51;38598 B15936.52;44957 B15936.53;37414 B159\
      36.84;41619 B15936.18;41605 B15936.19;45387 B15936.20;39510 B15936.42;41689 B15936.43;45\
      332 B15936.44;45505 B15936.45;42184 B15936.21;42987 B15936.22;46223 B15936.82;46288 B159\
      36.24;39437 B15936.54;45297 B15936.77;41693 B15936.56;45530 B15936.57;42137 B15936.25;46\
      229 B15936.26;42994 B15936.27;46318 B15936.28;46373 B15936.86;46419 B15936.80;46433 B159\
      36.69;46593 B15936.81;46649 B15936.29;46750 B15936.30;46767 B15936.31;46845 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13762 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1013343) 67108864, degreeTerms% "13762 1;13\
    768 -1;23039 -1;24004 -1;29301 -1;34004 -1;29519 -1;34137 -1;36067 -1;40144 -1;31479 -1;34\
    164 -1;39066 -1;40171 -1;39534 -1;40668 -1;44430 -1;44663 -1;38573 -1;44958 -1;41628 -1;45\
    388 -1;41687 -1;45504 -1;42989 -1;46289 -1;45311 -1;45531 -1;46246 -1;46320 -1;46417 -1;46\
    591 -1;46751 -1;46846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13768 B15936.0;23039 B15936.58;24004 B15936.59;29301 B15936.2;34004 B15936.4;29519 B15936\
      .35;34137 B15936.37;36067 B15936.6;40144 B15936.8;31479 B15936.76;34164 B15936.61;39066 \
      B15936.10;40171 B15936.12;39534 B15936.39;40668 B15936.41;44430 B15936.14;44663 B15936.1\
      6;38573 B15936.51;44958 B15936.53;41628 B15936.63;45388 B15936.20;41687 B15936.43;45504 \
      B15936.45;42989 B15936.22;46289 B15936.24;45311 B15936.77;45531 B15936.57;46246 B15936.6\
      4;46320 B15936.28;46417 B15936.80;46591 B15936.81;46751 B15936.30;46846 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13762 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-200489) 33554432, degreeTerms% "13762 1;13767 -\
    1;23065 -1;24004 -1;29343 -1;34004 -1;31509 -1;34137 -1;39100 -1;40144 -1;29543 -1;34164 -1;36\
    088 -1;40171 -1;39572 -1;40668 -1;44452 -1;44663 -1;38608 -1;44958 -1;41632 -1;45388 -1;45330 \
    -1;45504 -1;46224 -1;46289 -1;41702 -1;45531 -1;43011 -1;46320 -1;46432 -1;46591 -1;46769 -1;4\
    6846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13767 B15936.0;23065 B15936.66;24004 B15936.59;29343 B15936.3;34004 B15936.4;31509 B15936\
      .36;34137 B15936.37;39100 B15936.7;40144 B15936.8;29543 B15936.68;34164 B15936.61;36088 \
      B15936.11;40171 B15936.12;39572 B15936.40;40668 B15936.41;44452 B15936.15;44663 B15936.1\
      6;38608 B15936.52;44958 B15936.53;41632 B15936.74;45388 B15936.20;45330 B15936.44;45504 \
      B15936.45;46224 B15936.82;46289 B15936.24;41702 B15936.56;45531 B15936.57;43011 B15936.2\
      7;46320 B15936.28;46432 B15936.69;46591 B15936.81;46769 B15936.31;46846 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13762 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-514847) 67108864, degreeTerms% "13762 1;13766 -\
    1;25953 -1;29301 -1;29343 -1;34004 -1;33288 -1;36067 -1;39100 -1;40144 -1;33278 -1;39066 -1;36\
    088 -1;40171 -1;44205 -1;44430 -1;44452 -1;44663 -1;37438 -1;41628 -1;41632 -1;45388 -1;42205 \
    -1;42989 -1;46224 -1;46289 -1;42189 -1;46246 -1;43011 -1;46320 -1;46650 -1;46751 -1;46769 -1;4\
    6846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13766 B15936.0;25953 B15936.1;29301 B15936.2;29343 B15936.3;34004 B15936.4;33288 B15936.5;3606\
    7 B15936.6;39100 B15936.7;40144 B15936.8;33278 B15936.9;39066 B15936.10;36088 B15936.11;40171 \
    B15936.12;44205 B15936.13;44430 B15936.14;44452 B15936.15;44663 B15936.16;37438 B15936.17;4162\
    8 B15936.63;41632 B15936.74;45388 B15936.20;42205 B15936.21;42989 B15936.22;46224 B15936.82;46\
    289 B15936.24;42189 B15936.25;46246 B15936.64;43011 B15936.27;46320 B15936.28;46650 B15936.29;\
    46751 B15936.30;46769 B15936.31;46846 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13762 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-462609) 16777216, degreeTerms% "13762 1;13765 -\
    1;26864 -1;29519 -1;31509 -1;34137 -1;33288 -1;36067 -1;39100 -1;40144 -1;38723 -1;39534 -1;39\
    572 -1;40668 -1;44205 -1;44430 -1;44452 -1;44663 -1;39466 -1;41687 -1;45330 -1;45504 -1;42205 \
    -1;42989 -1;46224 -1;46289 -1;46365 -1;46417 -1;46432 -1;46591 -1;46650 -1;46751 -1;46769 -1;4\
    6846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13765 B15936.0;26864 B15936.34;29519 B15936.35;31509 B15936.36;34137 B15936.37;33288 B159\
      36.5;36067 B15936.6;39100 B15936.7;40144 B15936.8;38723 B15936.85;39534 B15936.39;39572 \
      B15936.40;40668 B15936.41;44205 B15936.13;44430 B15936.14;44452 B15936.15;44663 B15936.1\
      6;39466 B15936.42;41687 B15936.43;45330 B15936.44;45504 B15936.45;42205 B15936.21;42989 \
      B15936.22;46224 B15936.82;46289 B15936.24;46365 B15936.86;46417 B15936.80;46432 B15936.6\
      9;46591 B15936.81;46650 B15936.29;46751 B15936.30;46769 B15936.31;46846 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13762 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-253451) 33554432, degreeTerms% "13762 1;13\
    764 -1;26841 -1;31479 -1;29543 -1;34164 -1;33278 -1;39066 -1;36088 -1;40171 -1;38723 -1;39\
    534 -1;39572 -1;40668 -1;44205 -1;44430 -1;44452 -1;44663 -1;39449 -1;45311 -1;41702 -1;45\
    531 -1;42189 -1;46246 -1;43011 -1;46320 -1;46365 -1;46417 -1;46432 -1;46591 -1;46650 -1;46\
    751 -1;46769 -1;46846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13764 B15936.0;26841 B15936.72;31479 B15936.76;29543 B15936.68;34164 B15936.61;33278 B15936.9;\
    39066 B15936.10;36088 B15936.11;40171 B15936.12;38723 B15936.85;39534 B15936.39;39572 B15936.4\
    0;40668 B15936.41;44205 B15936.13;44430 B15936.14;44452 B15936.15;44663 B15936.16;39449 B15936\
    .54;45311 B15936.77;41702 B15936.56;45531 B15936.57;42189 B15936.25;46246 B15936.64;43011 B159\
    36.27;46320 B15936.28;46365 B15936.86;46417 B15936.80;46432 B15936.69;46591 B15936.81;46650 B1\
    5936.29;46751 B15936.30;46769 B15936.31;46846 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13762 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-29617) 1048576, degreeTerms% "13762 1;1376\
    3 -1;36815 -1;38573 -1;38608 -1;44958 -1;37438 -1;41628 -1;41632 -1;45388 -1;39466 -1;4168\
    7 -1;45330 -1;45504 -1;42205 -1;42989 -1;46224 -1;46289 -1;39449 -1;45311 -1;41702 -1;4553\
    1 -1;42189 -1;46246 -1;43011 -1;46320 -1;46365 -1;46417 -1;46432 -1;46591 -1;46650 -1;4675\
    1 -1;46769 -1;46846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13763 B15936.0;36815 B15936.50;38573 B15936.51;38608 B15936.52;44958 B15936.53;37438 B159\
      36.17;41628 B15936.63;41632 B15936.74;45388 B15936.20;39466 B15936.42;41687 B15936.43;45\
      330 B15936.44;45504 B15936.45;42205 B15936.21;42989 B15936.22;46224 B15936.82;46289 B159\
      36.24;39449 B15936.54;45311 B15936.77;41702 B15936.56;45531 B15936.57;42189 B15936.25;46\
      246 B15936.64;43011 B15936.27;46320 B15936.28;46365 B15936.86;46417 B15936.80;46432 B159\
      36.69;46591 B15936.81;46650 B15936.29;46751 B15936.30;46769 B15936.31;46846 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13769 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1254465) 67108864, degreeTerms% "13769 1;1\
    3775 -1;23040 -1;24005 -1;29302 -1;34013 -1;29524 -1;34150 -1;36052 -1;40145 -1;31491 -1;3\
    4180 -1;39078 -1;40179 -1;39560 -1;40682 -1;44433 -1;44664 -1;38532 -1;44933 -1;41595 -1;4\
    5389 -1;41650 -1;45506 -1;42963 -1;46290 -1;45343 -1;45540 -1;46247 -1;46321 -1;46420 -1;4\
    6594 -1;46752 -1;46847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13775 B15936.0;23040 B15936.58;24005 B15936.59;29302 B15936.2;34013 B15936.4;29524 B15936\
      .35;34150 B15936.37;36052 B15936.6;40145 B15936.8;31491 B15936.76;34180 B15936.61;39078 \
      B15936.10;40179 B15936.12;39560 B15936.39;40682 B15936.41;44433 B15936.14;44664 B15936.1\
      6;38532 B15936.51;44933 B15936.53;41595 B15936.63;45389 B15936.20;41650 B15936.43;45506 \
      B15936.45;42963 B15936.22;46290 B15936.24;45343 B15936.77;45540 B15936.57;46247 B15936.6\
      4;46321 B15936.28;46420 B15936.80;46594 B15936.81;46752 B15936.30;46847 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13769 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-199029) 16777216, degreeTerms% "13769 1;13\
    774 -1;23066 -1;24005 -1;29344 -1;34013 -1;31512 -1;34150 -1;39102 -1;40145 -1;29566 -1;34\
    180 -1;36093 -1;40179 -1;39584 -1;40682 -1;44454 -1;44664 -1;38582 -1;44933 -1;41631 -1;45\
    389 -1;45320 -1;45506 -1;46213 -1;46290 -1;41725 -1;45540 -1;43016 -1;46321 -1;46442 -1;46\
    594 -1;46770 -1;46847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13774 B15936.0;23066 B15936.66;24005 B15936.59;29344 B15936.3;34013 B15936.4;31512 B15936\
      .36;34150 B15936.37;39102 B15936.7;40145 B15936.8;29566 B15936.68;34180 B15936.61;36093 \
      B15936.11;40179 B15936.12;39584 B15936.40;40682 B15936.41;44454 B15936.15;44664 B15936.1\
      6;38582 B15936.52;44933 B15936.53;41631 B15936.19;45389 B15936.20;45320 B15936.44;45506 \
      B15936.45;46213 B15936.23;46290 B15936.24;41725 B15936.56;45540 B15936.57;43016 B15936.2\
      7;46321 B15936.28;46442 B15936.69;46594 B15936.81;46770 B15936.31;46847 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13769 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-636865) 33554432, degreeTerms% "13769 1;13\
    773 -1;25954 -1;29302 -1;29344 -1;34013 -1;33299 -1;36052 -1;39102 -1;40145 -1;33304 -1;39\
    078 -1;36093 -1;40179 -1;44208 -1;44433 -1;44454 -1;44664 -1;37422 -1;41595 -1;41631 -1;45\
    389 -1;42208 -1;42963 -1;46213 -1;46290 -1;42220 -1;46247 -1;43016 -1;46321 -1;46651 -1;46\
    752 -1;46770 -1;46847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13773 B15936.0;25954 B15936.1;29302 B15936.2;29344 B15936.3;34013 B15936.4;33299 B15936.5;3605\
    2 B15936.6;39102 B15936.7;40145 B15936.8;33304 B15936.9;39078 B15936.10;36093 B15936.11;40179 \
    B15936.12;44208 B15936.13;44433 B15936.14;44454 B15936.15;44664 B15936.16;37422 B15936.17;4159\
    5 B15936.63;41631 B15936.19;45389 B15936.20;42208 B15936.21;42963 B15936.22;46213 B15936.23;46\
    290 B15936.24;42220 B15936.25;46247 B15936.64;43016 B15936.27;46321 B15936.28;46651 B15936.29;\
    46752 B15936.30;46770 B15936.31;46847 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13769 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2058761) 67108864, degreeTerms% "13769 1;1\
    3772 -1;26895 -1;29524 -1;31512 -1;34150 -1;33299 -1;36052 -1;39102 -1;40145 -1;38743 -1;3\
    9560 -1;39584 -1;40682 -1;44208 -1;44433 -1;44454 -1;44664 -1;39478 -1;41650 -1;45320 -1;4\
    5506 -1;42208 -1;42963 -1;46213 -1;46290 -1;46388 -1;46420 -1;46442 -1;46594 -1;46651 -1;4\
    6752 -1;46770 -1;46847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13772 B15936.0;26895 B15936.34;29524 B15936.35;31512 B15936.36;34150 B15936.37;33299 B159\
      36.5;36052 B15936.6;39102 B15936.7;40145 B15936.8;38743 B15936.38;39560 B15936.39;39584 \
      B15936.40;40682 B15936.41;44208 B15936.13;44433 B15936.14;44454 B15936.15;44664 B15936.1\
      6;39478 B15936.42;41650 B15936.43;45320 B15936.44;45506 B15936.45;42208 B15936.21;42963 \
      B15936.22;46213 B15936.23;46290 B15936.24;46388 B15936.46;46420 B15936.80;46442 B15936.6\
      9;46594 B15936.81;46651 B15936.29;46752 B15936.30;46770 B15936.31;46847 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16016


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13769 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-179275) 8388608, degreeTerms% "13769 1;1377\
    1 -1;26902 -1;31491 -1;29566 -1;34180 -1;33304 -1;39078 -1;36093 -1;40179 -1;38743 -1;3956\
    0 -1;39584 -1;40682 -1;44208 -1;44433 -1;44454 -1;44664 -1;39486 -1;45343 -1;41725 -1;4554\
    0 -1;42220 -1;46247 -1;43016 -1;46321 -1;46388 -1;46420 -1;46442 -1;46594 -1;46651 -1;4675\
    2 -1;46770 -1;46847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13771 B15936.0;26902 B15936.72;31491 B15936.76;29566 B15936.68;34180 B15936.61;33304 B15936.9;\
    39078 B15936.10;36093 B15936.11;40179 B15936.12;38743 B15936.38;39560 B15936.39;39584 B15936.4\
    0;40682 B15936.41;44208 B15936.13;44433 B15936.14;44454 B15936.15;44664 B15936.16;39486 B15936\
    .54;45343 B15936.77;41725 B15936.56;45540 B15936.57;42220 B15936.25;46247 B15936.64;43016 B159\
    36.27;46321 B15936.28;46388 B15936.46;46420 B15936.80;46442 B15936.69;46594 B15936.81;46651 B1\
    5936.29;46752 B15936.30;46770 B15936.31;46847 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13769 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1942049) 67108864, degreeTerms% "13769 1;13\
    770 -1;36779 -1;38532 -1;38582 -1;44933 -1;37422 -1;41595 -1;41631 -1;45389 -1;39478 -1;41\
    650 -1;45320 -1;45506 -1;42208 -1;42963 -1;46213 -1;46290 -1;39486 -1;45343 -1;41725 -1;45\
    540 -1;42220 -1;46247 -1;43016 -1;46321 -1;46388 -1;46420 -1;46442 -1;46594 -1;46651 -1;46\
    752 -1;46770 -1;46847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13770 B15936.0;36779 B15936.50;38532 B15936.51;38582 B15936.52;44933 B15936.53;37422 B159\
      36.17;41595 B15936.63;41631 B15936.19;45389 B15936.20;39478 B15936.42;41650 B15936.43;45\
      320 B15936.44;45506 B15936.45;42208 B15936.21;42963 B15936.22;46213 B15936.23;46290 B159\
      36.24;39486 B15936.54;45343 B15936.77;41725 B15936.56;45540 B15936.57;42220 B15936.25;46\
      247 B15936.64;43016 B15936.27;46321 B15936.28;46388 B15936.46;46420 B15936.80;46442 B159\
      36.69;46594 B15936.81;46651 B15936.29;46752 B15936.30;46770 B15936.31;46847 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13776 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-465819) 33554432, degreeTerms% "13776 1;13780 -\
    1;23044 -1;24007 -1;29309 -1;34014 -1;29531 -1;34154 -2;36059 -1;40149 -2;31498 -1;39081 -1;39\
    563 -1;40683 -1;44436 -1;44665 -1;38537 -1;44937 -1;41605 -1;45390 -1;41660 -1;45510 -2;42971 \
    -1;46294 -2;45327 -1;46223 -1;46423 -1;46595 -1;46755 -1;46848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13780 B15936.33;23044 B15936.58;24007 B15936.59;29309 B15936.2;34014 B15936.4;29531 B15936.35;\
    34154 B15936.37;36059 B15936.6;40149 B15936.8;31498 B15936.76;34154 B15936.61;39081 B15936.10;\
    40149 B15936.12;39563 B15936.39;40683 B15936.41;44436 B15936.14;44665 B15936.16;38537 B15936.5\
    1;44937 B15936.53;41605 B15936.63;45390 B15936.20;41660 B15936.43;45510 B15936.45;42971 B15936\
    .22;46294 B15936.24;45327 B15936.55;45510 B15936.57;46223 B15936.26;46294 B15936.28;46423 B159\
    36.80;46595 B15936.81;46755 B15936.30;46848 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13776 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-465819) 33554432, degreeTerms% "13776 1;13780 -\
    1;23044 -1;24007 -1;29309 -1;34014 -1;31498 -1;34154 -2;39081 -1;40149 -2;29531 -1;36059 -1;39\
    563 -1;40683 -1;44436 -1;44665 -1;38537 -1;44937 -1;41605 -1;45390 -1;45327 -1;45510 -2;46223 \
    -1;46294 -2;41660 -1;42971 -1;46423 -1;46595 -1;46755 -1;46848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13780 B15936.33;23044 B15936.58;24007 B15936.59;29309 B15936.2;34014 B15936.4;29531 B15936.35;\
    34154 B15936.37;36059 B15936.6;40149 B15936.8;31498 B15936.76;34154 B15936.61;39081 B15936.10;\
    40149 B15936.12;39563 B15936.39;40683 B15936.41;44436 B15936.14;44665 B15936.16;38537 B15936.5\
    1;44937 B15936.53;41605 B15936.63;45390 B15936.20;41660 B15936.43;45510 B15936.45;42971 B15936\
    .22;46294 B15936.24;45327 B15936.55;45510 B15936.57;46223 B15936.26;46294 B15936.28;46423 B159\
    36.80;46595 B15936.81;46755 B15936.30;46848 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13776 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-527267) 33554432, degreeTerms% "13776 1;13779 -\
    1;25955 -1;29309 -2;34014 -1;33301 -2;36059 -2;39081 -2;40149 -2;44209 -1;44436 -2;44665 -1;37\
    423 -1;41605 -2;45390 -1;42211 -2;42971 -2;46223 -2;46294 -2;46652 -1;46755 -2;46848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13779 B15936.0;25955 B15936.1;29309 B15936.2;29309 B15936.3;34014 B15936.4;33301 B15936.5;3605\
    9 B15936.6;39081 B15936.7;40149 B15936.8;33301 B15936.9;39081 B15936.10;36059 B15936.11;40149 \
    B15936.12;44209 B15936.13;44436 B15936.14;44436 B15936.15;44665 B15936.16;37423 B15936.17;4160\
    5 B15936.63;41605 B15936.74;45390 B15936.20;42211 B15936.21;42971 B15936.22;46223 B15936.23;46\
    294 B15936.24;42211 B15936.25;46223 B15936.26;42971 B15936.27;46294 B15936.28;46652 B15936.29;\
    46755 B15936.30;46755 B15936.31;46848 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13776 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-134039) 16777216, degreeTerms% "13776 1;13778 -\
    1;26897 -1;29531 -1;31498 -1;34154 -1;33301 -1;36059 -1;39081 -1;40149 -1;38744 -1;39563 -2;40\
    683 -1;44209 -1;44436 -2;44665 -1;39479 -1;41660 -1;45327 -1;45510 -1;42211 -1;42971 -1;46223 \
    -1;46294 -1;46389 -1;46423 -2;46595 -1;46652 -1;46755 -2;46848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13778 B15936.33;26897 B15936.34;29531 B15936.35;31498 B15936.67;34154 B15936.37;33301 B15\
      936.5;36059 B15936.6;39081 B15936.7;40149 B15936.8;38744 B15936.38;39563 B15936.39;3956\
      3 B15936.40;40683 B15936.41;44209 B15936.13;44436 B15936.14;44436 B15936.15;44665 B15936\
      .16;39479 B15936.42;41660 B15936.43;45327 B15936.44;45510 B15936.45;42211 B15936.21;4297\
      1 B15936.22;46223 B15936.23;46294 B15936.24;46389 B15936.46;46423 B15936.80;46423 B15936\
      .69;46595 B15936.81;46652 B15936.29;46755 B15936.30;46755 B15936.31;46848 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13776 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-134039) 16777216, degreeTerms% "13776 1;13778 -\
    1;26897 -1;31498 -1;29531 -1;34154 -1;33301 -1;39081 -1;36059 -1;40149 -1;38744 -1;39563 -2;40\
    683 -1;44209 -1;44436 -2;44665 -1;39479 -1;45327 -1;41660 -1;45510 -1;42211 -1;46223 -1;42971 \
    -1;46294 -1;46389 -1;46423 -2;46595 -1;46652 -1;46755 -2;46848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13778 B15936.33;26897 B15936.34;29531 B15936.35;31498 B15936.67;34154 B15936.37;33301 B15\
      936.5;36059 B15936.6;39081 B15936.7;40149 B15936.8;38744 B15936.38;39563 B15936.39;3956\
      3 B15936.40;40683 B15936.41;44209 B15936.13;44436 B15936.14;44436 B15936.15;44665 B15936\
      .16;39479 B15936.42;41660 B15936.43;45327 B15936.44;45510 B15936.45;42211 B15936.21;4297\
      1 B15936.22;46223 B15936.23;46294 B15936.24;46389 B15936.46;46423 B15936.80;46423 B15936\
      .69;46595 B15936.81;46652 B15936.29;46755 B15936.30;46755 B15936.31;46848 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13776 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-750719) 33554432, degreeTerms% "13776 1;13777 -\
    1;36780 -1;38537 -2;44937 -1;37423 -1;41605 -2;45390 -1;39479 -2;41660 -2;45327 -2;45510 -2;42\
    211 -2;42971 -2;46223 -2;46294 -2;46389 -1;46423 -2;46595 -1;46652 -1;46755 -2;46848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13777 B15936.0;36780 B15936.50;38537 B15936.51;38537 B15936.52;44937 B15936.53;37423 B159\
      36.17;41605 B15936.63;41605 B15936.74;45390 B15936.20;39479 B15936.42;41660 B15936.43;45\
      327 B15936.44;45510 B15936.45;42211 B15936.21;42971 B15936.22;46223 B15936.23;46294 B159\
      36.24;39479 B15936.54;45327 B15936.55;41660 B15936.56;45510 B15936.57;42211 B15936.25;46\
      223 B15936.26;42971 B15936.27;46294 B15936.28;46389 B15936.46;46423 B15936.80;46423 B159\
      36.69;46595 B15936.81;46652 B15936.29;46755 B15936.30;46755 B15936.31;46848 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13781 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-785853) 67108864, degreeTerms% "13781 1;13787 -\
    1;23045 -1;24009 -1;29305 -1;34015 -1;29527 -1;34155 -1;36054 -1;40150 -1;31499 -1;34184 -1;39\
    083 -1;40182 -1;39565 -1;40685 -1;44437 -1;44667 -1;38539 -1;44942 -1;41599 -1;45393 -1;41654 \
    -1;45513 -1;42966 -1;46295 -1;45341 -1;45545 -1;46250 -1;46324 -1;46424 -1;46596 -1;46756 -1;4\
    6849 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13787 B15936.0;23045 B15936.58;24009 B15936.59;29305 B15936.2;34015 B15936.4;29527 B15936\
      .35;34155 B15936.37;36054 B15936.6;40150 B15936.8;31499 B15936.76;34184 B15936.61;39083 \
      B15936.10;40182 B15936.12;39565 B15936.39;40685 B15936.41;44437 B15936.14;44667 B15936.1\
      6;38539 B15936.51;44942 B15936.53;41599 B15936.63;45393 B15936.20;41654 B15936.43;45513 \
      B15936.45;42966 B15936.22;46295 B15936.24;45341 B15936.77;45545 B15936.57;46250 B15936.6\
      4;46324 B15936.28;46424 B15936.47;46596 B15936.49;46756 B15936.30;46849 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13781 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1334225) 67108864, degreeTerms% "13781 1;13\
    786 -1;23068 -1;24009 -1;29335 -1;34015 -1;31505 -1;34155 -1;39103 -1;40150 -1;29567 -1;34\
    184 -1;36086 -1;40182 -1;39588 -1;40685 -1;44456 -1;44667 -1;38586 -1;44942 -1;41621 -1;45\
    393 -1;45302 -1;45513 -1;46215 -1;46295 -1;41723 -1;45545 -1;43008 -1;46324 -1;46446 -1;46\
    596 -1;46772 -1;46849 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13786 B15936.0;23068 B15936.66;24009 B15936.59;29335 B15936.3;34015 B15936.4;31505 B15936\
      .67;34155 B15936.37;39103 B15936.7;40150 B15936.8;29567 B15936.68;34184 B15936.61;36086 \
      B15936.11;40182 B15936.12;39588 B15936.40;40685 B15936.41;44456 B15936.15;44667 B15936.1\
      6;38586 B15936.52;44942 B15936.53;41621 B15936.19;45393 B15936.20;45302 B15936.83;45513 \
      B15936.45;46215 B15936.23;46295 B15936.24;41723 B15936.56;45545 B15936.57;43008 B15936.2\
      7;46324 B15936.28;46446 B15936.69;46596 B15936.49;46772 B15936.31;46849 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13781 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-530367) 67108864, degreeTerms% "13781 1;13\
    785 -1;25936 -1;29305 -1;29335 -1;34015 -1;33236 -1;36054 -1;39103 -1;40150 -1;33268 -1;39\
    083 -1;36086 -1;40182 -1;44210 -1;44437 -1;44456 -1;44667 -1;37409 -1;41599 -1;41621 -1;45\
    393 -1;42140 -1;42966 -1;46215 -1;46295 -1;42185 -1;46250 -1;43008 -1;46324 -1;46653 -1;46\
    756 -1;46772 -1;46849 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13785 B15936.0;25936 B15936.1;29305 B15936.2;29335 B15936.3;34015 B15936.4;33236 B15936.5;3605\
    4 B15936.6;39103 B15936.7;40150 B15936.8;33268 B15936.9;39083 B15936.10;36086 B15936.11;40182 \
    B15936.12;44210 B15936.13;44437 B15936.14;44456 B15936.15;44667 B15936.16;37409 B15936.17;4159\
    9 B15936.63;41621 B15936.19;45393 B15936.20;42140 B15936.21;42966 B15936.22;46215 B15936.23;46\
    295 B15936.24;42185 B15936.25;46250 B15936.64;43008 B15936.27;46324 B15936.28;46653 B15936.29;\
    46756 B15936.30;46772 B15936.31;46849 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13781 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-488273) 33554432, degreeTerms% "13781 1;13\
    784 -1;26856 -1;29527 -1;31505 -1;34155 -1;33236 -1;36054 -1;39103 -1;40150 -1;38740 -1;39\
    565 -1;39588 -1;40685 -1;44210 -1;44437 -1;44456 -1;44667 -1;39440 -1;41654 -1;45302 -1;45\
    513 -1;42140 -1;42966 -1;46215 -1;46295 -1;46383 -1;46424 -1;46446 -1;46596 -1;46653 -1;46\
    756 -1;46772 -1;46849 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13784 B15936.0;26856 B15936.34;29527 B15936.35;31505 B15936.67;34155 B15936.37;33236 B159\
      36.5;36054 B15936.6;39103 B15936.7;40150 B15936.8;38740 B15936.78;39565 B15936.39;39588 \
      B15936.40;40685 B15936.41;44210 B15936.13;44437 B15936.14;44456 B15936.15;44667 B15936.1\
      6;39440 B15936.42;41654 B15936.43;45302 B15936.83;45513 B15936.45;42140 B15936.21;42966 \
      B15936.22;46215 B15936.23;46295 B15936.24;46383 B15936.79;46424 B15936.47;46446 B15936.6\
      9;46596 B15936.49;46653 B15936.29;46756 B15936.30;46772 B15936.31;46849 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13781 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1077071) 67108864, degreeTerms% "13781 1;1\
    3783 -1;26903 -1;31499 -1;29567 -1;34184 -1;33268 -1;39083 -1;36086 -1;40182 -1;38740 -1;3\
    9565 -1;39588 -1;40685 -1;44210 -1;44437 -1;44456 -1;44667 -1;39492 -1;45341 -1;41723 -1;4\
    5545 -1;42185 -1;46250 -1;43008 -1;46324 -1;46383 -1;46424 -1;46446 -1;46596 -1;46653 -1;4\
    6756 -1;46772 -1;46849 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13783 B15936.0;26903 B15936.72;31499 B15936.76;29567 B15936.68;34184 B15936.61;33268 B15936.9;\
    39083 B15936.10;36086 B15936.11;40182 B15936.12;38740 B15936.78;39565 B15936.39;39588 B15936.4\
    0;40685 B15936.41;44210 B15936.13;44437 B15936.14;44456 B15936.15;44667 B15936.16;39492 B15936\
    .54;45341 B15936.77;41723 B15936.56;45545 B15936.57;42185 B15936.25;46250 B15936.64;43008 B159\
    36.27;46324 B15936.28;46383 B15936.79;46424 B15936.47;46446 B15936.69;46596 B15936.49;46653 B1\
    5936.29;46756 B15936.30;46772 B15936.31;46849 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13781 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-898489) 67108864, degreeTerms% "13781 1;13\
    782 -1;36783 -1;38539 -1;38586 -1;44942 -1;37409 -1;41599 -1;41621 -1;45393 -1;39440 -1;41\
    654 -1;45302 -1;45513 -1;42140 -1;42966 -1;46215 -1;46295 -1;39492 -1;45341 -1;41723 -1;45\
    545 -1;42185 -1;46250 -1;43008 -1;46324 -1;46383 -1;46424 -1;46446 -1;46596 -1;46653 -1;46\
    756 -1;46772 -1;46849 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13782 B15936.0;36783 B15936.50;38539 B15936.51;38586 B15936.52;44942 B15936.53;37409 B159\
      36.17;41599 B15936.63;41621 B15936.19;45393 B15936.20;39440 B15936.42;41654 B15936.43;45\
      302 B15936.83;45513 B15936.45;42140 B15936.21;42966 B15936.22;46215 B15936.23;46295 B159\
      36.24;39492 B15936.54;45341 B15936.77;41723 B15936.56;45545 B15936.57;42185 B15936.25;46\
      250 B15936.64;43008 B15936.27;46324 B15936.28;46383 B15936.79;46424 B15936.47;46446 B159\
      36.69;46596 B15936.49;46653 B15936.29;46756 B15936.30;46772 B15936.31;46849 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13788 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-879857) 67108864, degreeTerms% "13788 1;13\
    794 -1;23046 -1;24010 -1;29306 -1;34016 -1;29532 -1;34158 -1;36056 -1;40152 -1;31493 -1;34\
    181 -1;39082 -1;40180 -1;39567 -1;40686 -1;44438 -1;44668 -1;38541 -1;44943 -1;41602 -1;45\
    394 -1;41659 -1;45515 -1;42968 -1;46296 -1;45306 -1;45543 -1;46233 -1;46323 -1;46425 -1;46\
    597 -1;46757 -1;46850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13794 B15936.0;23046 B15936.58;24010 B15936.59;29306 B15936.2;34016 B15936.4;29532 B15936\
      .35;34158 B15936.37;36056 B15936.6;40152 B15936.8;31493 B15936.76;34181 B15936.61;39082 \
      B15936.10;40180 B15936.12;39567 B15936.39;40686 B15936.41;44438 B15936.14;44668 B15936.1\
      6;38541 B15936.51;44943 B15936.53;41602 B15936.63;45394 B15936.20;41659 B15936.43;45515 \
      B15936.45;42968 B15936.22;46296 B15936.24;45306 B15936.77;45543 B15936.57;46233 B15936.2\
      6;46323 B15936.28;46425 B15936.80;46597 B15936.81;46757 B15936.30;46850 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13788 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-277607) 16777216, degreeTerms% "13788 1;13\
    793 -1;23067 -1;24010 -1;29330 -1;34016 -1;31514 -1;34158 -1;39104 -1;40152 -1;29552 -1;34\
    181 -1;36075 -1;40180 -1;39586 -1;40686 -1;44455 -1;44668 -1;38584 -1;44943 -1;41603 -1;45\
    394 -1;45325 -1;45515 -1;46218 -1;46296 -1;41698 -1;45543 -1;42996 -1;46323 -1;46445 -1;46\
    597 -1;46771 -1;46850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13793 B15936.0;23067 B15936.66;24010 B15936.59;29330 B15936.3;34016 B15936.4;31514 B15936\
      .36;34158 B15936.37;39104 B15936.7;40152 B15936.8;29552 B15936.68;34181 B15936.61;36075 \
      B15936.11;40180 B15936.12;39586 B15936.40;40686 B15936.41;44455 B15936.15;44668 B15936.1\
      6;38584 B15936.52;44943 B15936.53;41603 B15936.19;45394 B15936.20;45325 B15936.44;45515 \
      B15936.45;46218 B15936.23;46296 B15936.24;41698 B15936.56;45543 B15936.57;42996 B15936.2\
      7;46323 B15936.28;46445 B15936.69;46597 B15936.81;46771 B15936.31;46850 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16032


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13788 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-245081) 16777216, degreeTerms% "13788 1;13792 -\
    1;25938 -1;29306 -1;29330 -1;34016 -1;33266 -1;36056 -1;39104 -1;40152 -1;33238 -1;39082 -1;36\
    075 -1;40180 -1;44211 -1;44438 -1;44455 -1;44668 -1;37410 -1;41602 -1;41603 -1;45394 -1;42182 \
    -1;42968 -1;46218 -1;46296 -1;42143 -1;46233 -1;42996 -1;46323 -1;46654 -1;46757 -1;46771 -1;4\
    6850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13792 B15936.0;25938 B15936.87;29306 B15936.2;29330 B15936.3;34016 B15936.4;33266 B15936.5;360\
    56 B15936.6;39104 B15936.7;40152 B15936.8;33238 B15936.9;39082 B15936.10;36075 B15936.11;4018\
    0 B15936.12;44211 B15936.13;44438 B15936.14;44455 B15936.15;44668 B15936.16;37410 B15936.84;41\
    602 B15936.63;41603 B15936.19;45394 B15936.20;42182 B15936.21;42968 B15936.22;46218 B15936.23;\
    46296 B15936.24;42143 B15936.25;46233 B15936.26;42996 B15936.27;46323 B15936.28;46654 B15936.2\
    9;46757 B15936.30;46771 B15936.31;46850 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13788 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-957857) 67108864, degreeTerms% "13788 1;13791 -\
    1;26898 -1;29532 -1;31514 -1;34158 -1;33266 -1;36056 -1;39104 -1;40152 -1;38742 -1;39567 -1;39\
    586 -1;40686 -1;44211 -1;44438 -1;44455 -1;44668 -1;39485 -1;41659 -1;45325 -1;45515 -1;42182 \
    -1;42968 -1;46218 -1;46296 -1;46384 -1;46425 -1;46445 -1;46597 -1;46654 -1;46757 -1;46771 -1;4\
    6850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13791 B15936.0;26898 B15936.34;29532 B15936.35;31514 B15936.36;34158 B15936.37;33266 B159\
      36.5;36056 B15936.6;39104 B15936.7;40152 B15936.8;38742 B15936.85;39567 B15936.39;39586 \
      B15936.40;40686 B15936.41;44211 B15936.13;44438 B15936.14;44455 B15936.15;44668 B15936.1\
      6;39485 B15936.42;41659 B15936.43;45325 B15936.44;45515 B15936.45;42182 B15936.21;42968 \
      B15936.22;46218 B15936.23;46296 B15936.24;46384 B15936.86;46425 B15936.80;46445 B15936.6\
      9;46597 B15936.81;46654 B15936.29;46757 B15936.30;46771 B15936.31;46850 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13788 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1268101) 67108864, degreeTerms% "13788 1;13\
    790 -1;26858 -1;31493 -1;29552 -1;34181 -1;33238 -1;39082 -1;36075 -1;40180 -1;38742 -1;39\
    567 -1;39586 -1;40686 -1;44211 -1;44438 -1;44455 -1;44668 -1;39441 -1;45306 -1;41698 -1;45\
    543 -1;42143 -1;46233 -1;42996 -1;46323 -1;46384 -1;46425 -1;46445 -1;46597 -1;46654 -1;46\
    757 -1;46771 -1;46850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13790 B15936.0;26858 B15936.72;31493 B15936.76;29552 B15936.68;34181 B15936.61;33238 B15936.9;\
    39082 B15936.10;36075 B15936.11;40180 B15936.12;38742 B15936.85;39567 B15936.39;39586 B15936.4\
    0;40686 B15936.41;44211 B15936.13;44438 B15936.14;44455 B15936.15;44668 B15936.16;39441 B15936\
    .54;45306 B15936.77;41698 B15936.56;45543 B15936.57;42143 B15936.25;46233 B15936.26;42996 B159\
    36.27;46323 B15936.28;46384 B15936.86;46425 B15936.80;46445 B15936.69;46597 B15936.81;46654 B1\
    5936.29;46757 B15936.30;46771 B15936.31;46850 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13788 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1805665) 67108864, degreeTerms% "13788 1;13\
    789 -1;36785 -1;38541 -1;38584 -1;44943 -1;37410 -1;41602 -1;41603 -1;45394 -1;39485 -1;41\
    659 -1;45325 -1;45515 -1;42182 -1;42968 -1;46218 -1;46296 -1;39441 -1;45306 -1;41698 -1;45\
    543 -1;42143 -1;46233 -1;42996 -1;46323 -1;46384 -1;46425 -1;46445 -1;46597 -1;46654 -1;46\
    757 -1;46771 -1;46850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13789 B15936.0;36785 B15936.50;38541 B15936.51;38584 B15936.52;44943 B15936.53;37410 B159\
      36.84;41602 B15936.63;41603 B15936.19;45394 B15936.20;39485 B15936.42;41659 B15936.43;45\
      325 B15936.44;45515 B15936.45;42182 B15936.21;42968 B15936.22;46218 B15936.23;46296 B159\
      36.24;39441 B15936.54;45306 B15936.77;41698 B15936.56;45543 B15936.57;42143 B15936.25;46\
      233 B15936.26;42996 B15936.27;46323 B15936.28;46384 B15936.86;46425 B15936.80;46445 B159\
      36.69;46597 B15936.81;46654 B15936.29;46757 B15936.30;46771 B15936.31;46850 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13795 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1060869) 67108864, degreeTerms% "13795 1;13\
    801 -1;23047 -1;24011 -1;29310 -1;34018 -1;29528 -1;34156 -1;36058 -1;40154 -1;31494 -1;34\
    182 -1;39085 -1;40184 -1;39564 -1;40684 -1;44439 -1;44669 -1;38543 -1;44944 -1;41604 -1;45\
    395 -1;41657 -1;45514 -1;42970 -1;46297 -1;45333 -1;45544 -1;46251 -1;46325 -1;46424 -1;46\
    596 -1;46758 -1;46851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13801 B15936.0;23047 B15936.58;24011 B15936.59;29310 B15936.2;34018 B15936.4;29528 B15936\
      .35;34156 B15936.37;36058 B15936.6;40154 B15936.8;31494 B15936.76;34182 B15936.61;39085 \
      B15936.10;40184 B15936.12;39564 B15936.39;40684 B15936.41;44439 B15936.14;44669 B15936.1\
      6;38543 B15936.51;44944 B15936.53;41604 B15936.63;45395 B15936.20;41657 B15936.43;45514 \
      B15936.45;42970 B15936.22;46297 B15936.24;45333 B15936.77;45544 B15936.57;46251 B15936.6\
      4;46325 B15936.28;46424 B15936.80;46596 B15936.81;46758 B15936.30;46851 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13795 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-119453) 4194304, degreeTerms% "13795 1;1380\
    0 -1;23069 -1;24011 -1;29345 -1;34018 -1;31510 -1;34156 -1;39106 -1;40154 -1;29557 -1;3418\
    2 -1;36092 -1;40184 -1;39585 -1;40684 -1;44457 -1;44669 -1;38588 -1;44944 -1;41634 -1;4539\
    5 -1;45323 -1;45514 -1;46221 -1;46297 -1;41716 -1;45544 -1;43015 -1;46325 -1;46444 -1;4659\
    6 -1;46773 -1;46851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13800 B15936.0;23069 B15936.66;24011 B15936.59;29345 B15936.3;34018 B15936.4;31510 B15936\
      .67;34156 B15936.37;39106 B15936.7;40154 B15936.8;29557 B15936.68;34182 B15936.61;36092 \
      B15936.11;40184 B15936.12;39585 B15936.40;40684 B15936.41;44457 B15936.15;44669 B15936.1\
      6;38588 B15936.52;44944 B15936.53;41634 B15936.19;45395 B15936.20;45323 B15936.44;45514 \
      B15936.45;46221 B15936.23;46297 B15936.24;41716 B15936.56;45544 B15936.57;43015 B15936.2\
      7;46325 B15936.28;46444 B15936.69;46596 B15936.81;46773 B15936.31;46851 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13795 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-814869) 67108864, degreeTerms% "13795 1;13799 -\
    1;25956 -1;29310 -1;29345 -1;34018 -1;33287 -1;36058 -1;39106 -1;40154 -1;33289 -1;39085 -1;36\
    092 -1;40184 -1;44213 -1;44439 -1;44457 -1;44669 -1;37428 -1;41604 -1;41634 -1;45395 -1;42203 \
    -1;42970 -1;46221 -1;46297 -1;42206 -1;46251 -1;43015 -1;46325 -1;46655 -1;46758 -1;46773 -1;4\
    6851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13799 B15936.0;25956 B15936.1;29310 B15936.2;29345 B15936.3;34018 B15936.4;33287 B15936.5;3605\
    8 B15936.6;39106 B15936.7;40154 B15936.8;33289 B15936.9;39085 B15936.10;36092 B15936.11;40184 \
    B15936.12;44213 B15936.13;44439 B15936.14;44457 B15936.15;44669 B15936.16;37428 B15936.17;4160\
    4 B15936.63;41634 B15936.19;45395 B15936.20;42203 B15936.21;42970 B15936.22;46221 B15936.23;46\
    297 B15936.24;42206 B15936.25;46251 B15936.64;43015 B15936.27;46325 B15936.28;46655 B15936.29;\
    46758 B15936.30;46773 B15936.31;46851 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13795 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2542961) 67108864, degreeTerms% "13795 1;13\
    798 -1;26865 -1;29528 -1;31510 -1;34156 -1;33287 -1;36058 -1;39106 -1;40154 -1;38728 -1;39\
    564 -1;39585 -1;40684 -1;44213 -1;44439 -1;44457 -1;44669 -1;39461 -1;41657 -1;45323 -1;45\
    514 -1;42203 -1;42970 -1;46221 -1;46297 -1;46368 -1;46424 -1;46444 -1;46596 -1;46655 -1;46\
    758 -1;46773 -1;46851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13798 B15936.0;26865 B15936.34;29528 B15936.35;31510 B15936.67;34156 B15936.37;33287 B159\
      36.5;36058 B15936.6;39106 B15936.7;40154 B15936.8;38728 B15936.78;39564 B15936.39;39585 \
      B15936.40;40684 B15936.41;44213 B15936.13;44439 B15936.14;44457 B15936.15;44669 B15936.1\
      6;39461 B15936.42;41657 B15936.43;45323 B15936.44;45514 B15936.45;42203 B15936.21;42970 \
      B15936.22;46221 B15936.23;46297 B15936.24;46368 B15936.79;46424 B15936.80;46444 B15936.6\
      9;46596 B15936.81;46655 B15936.29;46758 B15936.30;46773 B15936.31;46851 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13795 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-273423) 16777216, degreeTerms% "13795 1;13797 -\
    1;26867 -1;31494 -1;29557 -1;34182 -1;33289 -1;39085 -1;36092 -1;40184 -1;38728 -1;39564 -1;39\
    585 -1;40684 -1;44213 -1;44439 -1;44457 -1;44669 -1;39462 -1;45333 -1;41716 -1;45544 -1;42206 \
    -1;46251 -1;43015 -1;46325 -1;46368 -1;46424 -1;46444 -1;46596 -1;46655 -1;46758 -1;46773 -1;4\
    6851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13797 B15936.0;26867 B15936.72;31494 B15936.76;29557 B15936.68;34182 B15936.61;33289 B15936.9;\
    39085 B15936.10;36092 B15936.11;40184 B15936.12;38728 B15936.78;39564 B15936.39;39585 B15936.4\
    0;40684 B15936.41;44213 B15936.13;44439 B15936.14;44457 B15936.15;44669 B15936.16;39462 B15936\
    .54;45333 B15936.77;41716 B15936.56;45544 B15936.57;42206 B15936.25;46251 B15936.64;43015 B159\
    36.27;46325 B15936.28;46368 B15936.79;46424 B15936.80;46444 B15936.69;46596 B15936.81;46655 B1\
    5936.29;46758 B15936.30;46773 B15936.31;46851 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13795 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-526343) 16777216, degreeTerms% "13795 1;13796 -\
    1;36789 -1;38543 -1;38588 -1;44944 -1;37428 -1;41604 -1;41634 -1;45395 -1;39461 -1;41657 -1;45\
    323 -1;45514 -1;42203 -1;42970 -1;46221 -1;46297 -1;39462 -1;45333 -1;41716 -1;45544 -1;42206 \
    -1;46251 -1;43015 -1;46325 -1;46368 -1;46424 -1;46444 -1;46596 -1;46655 -1;46758 -1;46773 -1;4\
    6851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13796 B15936.0;36789 B15936.50;38543 B15936.51;38588 B15936.52;44944 B15936.53;37428 B159\
      36.17;41604 B15936.63;41634 B15936.19;45395 B15936.20;39461 B15936.42;41657 B15936.43;45\
      323 B15936.44;45514 B15936.45;42203 B15936.21;42970 B15936.22;46221 B15936.23;46297 B159\
      36.24;39462 B15936.54;45333 B15936.77;41716 B15936.56;45544 B15936.57;42206 B15936.25;46\
      251 B15936.64;43015 B15936.27;46325 B15936.28;46368 B15936.79;46424 B15936.80;46444 B159\
      36.69;46596 B15936.81;46655 B15936.29;46758 B15936.30;46773 B15936.31;46851 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13802 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-246161) 16777216, degreeTerms% "13802 1;13\
    808 -1;23070 -1;24012 -1;29326 -1;34019 -1;29548 -1;34185 -1;36070 -1;40185 -1;31515 -1;34\
    194 -1;39113 -1;40194 -1;39595 -1;40689 -1;44459 -1;44673 -1;38595 -1;44962 -1;41595 -1;45\
    403 -1;41692 -1;45555 -1;42991 -1;46326 -1;45340 -1;45560 -1;46247 -1;46329 -1;46447 -1;46\
    598 -1;46774 -1;46852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13808 B15936.0;23070 B15936.58;24012 B15936.59;29326 B15936.2;34019 B15936.4;29548 B15936\
      .35;34185 B15936.37;36070 B15936.6;40185 B15936.8;31515 B15936.60;34194 B15936.61;39113 \
      B15936.10;40194 B15936.12;39595 B15936.39;40689 B15936.41;44459 B15936.14;44673 B15936.1\
      6;38595 B15936.51;44962 B15936.53;41595 B15936.18;45403 B15936.20;41692 B15936.43;45555 \
      B15936.45;42991 B15936.22;46326 B15936.24;45340 B15936.55;45560 B15936.57;46247 B15936.2\
      6;46329 B15936.28;46447 B15936.47;46598 B15936.49;46774 B15936.30;46852 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13802 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-209771) 16777216, degreeTerms% "13802 1;13\
    807 -1;23073 -1;24012 -1;29332 -1;34019 -1;31500 -1;34185 -1;39108 -1;40185 -1;29568 -1;34\
    194 -1;36081 -1;40194 -1;39602 -1;40689 -1;44463 -1;44673 -1;38604 -1;44962 -1;41617 -1;45\
    403 -1;45296 -1;45555 -1;46225 -1;46326 -1;41722 -1;45560 -1;43005 -1;46329 -1;46450 -1;46\
    598 -1;46777 -1;46852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13807 B15936.0;23073 B15936.66;24012 B15936.59;29332 B15936.3;34019 B15936.4;31500 B15936\
      .67;34185 B15936.37;39108 B15936.7;40185 B15936.8;29568 B15936.68;34194 B15936.61;36081 \
      B15936.11;40194 B15936.12;39602 B15936.40;40689 B15936.41;44463 B15936.15;44673 B15936.1\
      6;38604 B15936.52;44962 B15936.53;41617 B15936.19;45403 B15936.20;45296 B15936.83;45555 \
      B15936.45;46225 B15936.23;46326 B15936.24;41722 B15936.56;45560 B15936.57;43005 B15936.2\
      7;46329 B15936.28;46450 B15936.69;46598 B15936.49;46777 B15936.31;46852 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13802 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-717527) 67108864, degreeTerms% "13802 1;13\
    806 -1;25931 -1;29326 -1;29332 -1;34019 -1;33227 -1;36070 -1;39108 -1;40185 -1;33260 -1;39\
    113 -1;36081 -1;40194 -1;44216 -1;44459 -1;44463 -1;44673 -1;37406 -1;41595 -1;41617 -1;45\
    403 -1;42132 -1;42991 -1;46225 -1;46326 -1;42178 -1;46247 -1;43005 -1;46329 -1;46656 -1;46\
    774 -1;46777 -1;46852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13806 B15936.0;25931 B15936.1;29326 B15936.2;29332 B15936.3;34019 B15936.4;33227 B15936.5;3607\
    0 B15936.6;39108 B15936.7;40185 B15936.8;33260 B15936.9;39113 B15936.10;36081 B15936.11;40194 \
    B15936.12;44216 B15936.13;44459 B15936.14;44463 B15936.15;44673 B15936.16;37406 B15936.17;4159\
    5 B15936.18;41617 B15936.19;45403 B15936.20;42132 B15936.21;42991 B15936.22;46225 B15936.23;46\
    326 B15936.24;42178 B15936.25;46247 B15936.26;43005 B15936.27;46329 B15936.28;46656 B15936.29;\
    46774 B15936.30;46777 B15936.31;46852 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13802 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-66543) 8388608, degreeTerms% "13802 1;1380\
    5 -1;26850 -1;29548 -1;31500 -1;34185 -1;33227 -1;36070 -1;39108 -1;40185 -1;38735 -1;3959\
    5 -1;39602 -1;40689 -1;44216 -1;44459 -1;44463 -1;44673 -1;39436 -1;41692 -1;45296 -1;4555\
    5 -1;42132 -1;42991 -1;46225 -1;46326 -1;46379 -1;46447 -1;46450 -1;46598 -1;46656 -1;4677\
    4 -1;46777 -1;46852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13805 B15936.0;26850 B15936.34;29548 B15936.35;31500 B15936.67;34185 B15936.37;33227 B159\
      36.5;36070 B15936.6;39108 B15936.7;40185 B15936.8;38735 B15936.78;39595 B15936.39;39602 \
      B15936.40;40689 B15936.41;44216 B15936.13;44459 B15936.14;44463 B15936.15;44673 B15936.1\
      6;39436 B15936.42;41692 B15936.43;45296 B15936.83;45555 B15936.45;42132 B15936.21;42991 \
      B15936.22;46225 B15936.23;46326 B15936.24;46379 B15936.79;46447 B15936.47;46450 B15936.6\
      9;46598 B15936.49;46656 B15936.29;46774 B15936.30;46777 B15936.31;46852 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13802 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-668115) 67108864, degreeTerms% "13802 1;13\
    804 -1;26904 -1;31515 -1;29568 -1;34194 -1;33260 -1;39113 -1;36081 -1;40194 -1;38735 -1;39\
    595 -1;39602 -1;40689 -1;44216 -1;44459 -1;44463 -1;44673 -1;39513 -1;45340 -1;41722 -1;45\
    560 -1;42178 -1;46247 -1;43005 -1;46329 -1;46379 -1;46447 -1;46450 -1;46598 -1;46656 -1;46\
    774 -1;46777 -1;46852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13804 B15936.0;26904 B15936.72;31515 B15936.60;29568 B15936.68;34194 B15936.61;33260 B15936.9;\
    39113 B15936.10;36081 B15936.11;40194 B15936.12;38735 B15936.78;39595 B15936.39;39602 B15936.4\
    0;40689 B15936.41;44216 B15936.13;44459 B15936.14;44463 B15936.15;44673 B15936.16;39513 B15936\
    .54;45340 B15936.55;41722 B15936.56;45560 B15936.57;42178 B15936.25;46247 B15936.26;43005 B159\
    36.27;46329 B15936.28;46379 B15936.79;46447 B15936.47;46450 B15936.69;46598 B15936.49;46656 B1\
    5936.29;46774 B15936.30;46777 B15936.31;46852 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13802 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-11275) 1048576, degreeTerms% "13802 1;1380\
    3 -1;36804 -1;38595 -1;38604 -1;44962 -1;37406 -1;41595 -1;41617 -1;45403 -1;39436 -1;4169\
    2 -1;45296 -1;45555 -1;42132 -1;42991 -1;46225 -1;46326 -1;39513 -1;45340 -1;41722 -1;4556\
    0 -1;42178 -1;46247 -1;43005 -1;46329 -1;46379 -1;46447 -1;46450 -1;46598 -1;46656 -1;4677\
    4 -1;46777 -1;46852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13803 B15936.0;36804 B15936.50;38595 B15936.51;38604 B15936.52;44962 B15936.53;37406 B159\
      36.17;41595 B15936.18;41617 B15936.19;45403 B15936.20;39436 B15936.42;41692 B15936.43;45\
      296 B15936.83;45555 B15936.45;42132 B15936.21;42991 B15936.22;46225 B15936.23;46326 B159\
      36.24;39513 B15936.54;45340 B15936.55;41722 B15936.56;45560 B15936.57;42178 B15936.25;46\
      247 B15936.26;43005 B15936.27;46329 B15936.28;46379 B15936.79;46447 B15936.47;46450 B159\
      36.69;46598 B15936.49;46656 B15936.29;46774 B15936.30;46777 B15936.31;46852 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16048


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13809 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-349517) 67108864, degreeTerms% "13809 1;13813 -\
    1;23071 -1;24013 -1;29327 -1;34020 -1;29553 -1;34188 -2;36072 -1;40187 -2;31506 -1;39109 -1;39\
    597 -1;40691 -1;44460 -1;44674 -1;38597 -1;44963 -1;41597 -1;45404 -1;41697 -1;45557 -2;42993 \
    -1;46327 -2;45305 -1;46228 -1;46449 -1;46599 -1;46775 -1;46853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13813 B15936.33;23071 B15936.58;24013 B15936.59;29327 B15936.2;34020 B15936.4;29553 B15936.35;\
    34188 B15936.37;36072 B15936.6;40187 B15936.8;31506 B15936.76;34188 B15936.61;39109 B15936.10;\
    40187 B15936.12;39597 B15936.39;40691 B15936.41;44460 B15936.14;44674 B15936.16;38597 B15936.5\
    1;44963 B15936.53;41597 B15936.18;45404 B15936.20;41697 B15936.43;45557 B15936.45;42993 B15936\
    .22;46327 B15936.24;45305 B15936.77;45557 B15936.57;46228 B15936.26;46327 B15936.28;46449 B159\
    36.47;46599 B15936.88;46775 B15936.30;46853 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13809 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-349517) 67108864, degreeTerms% "13809 1;13813 -\
    1;23071 -1;24013 -1;29327 -1;34020 -1;31506 -1;34188 -2;39109 -1;40187 -2;29553 -1;36072 -1;39\
    597 -1;40691 -1;44460 -1;44674 -1;38597 -1;44963 -1;41597 -1;45404 -1;45305 -1;45557 -2;46228 \
    -1;46327 -2;41697 -1;42993 -1;46449 -1;46599 -1;46775 -1;46853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13813 B15936.33;23071 B15936.58;24013 B15936.59;29327 B15936.2;34020 B15936.4;29553 B15936.35;\
    34188 B15936.37;36072 B15936.6;40187 B15936.8;31506 B15936.76;34188 B15936.61;39109 B15936.10;\
    40187 B15936.12;39597 B15936.39;40691 B15936.41;44460 B15936.14;44674 B15936.16;38597 B15936.5\
    1;44963 B15936.53;41597 B15936.18;45404 B15936.20;41697 B15936.43;45557 B15936.45;42993 B15936\
    .22;46327 B15936.24;45305 B15936.77;45557 B15936.57;46228 B15936.26;46327 B15936.28;46449 B159\
    36.47;46599 B15936.88;46775 B15936.30;46853 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13809 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1852293) 67108864, degreeTerms% "13809 1;13812 \
    -1;25932 -1;29327 -2;34020 -1;33230 -2;36072 -2;39109 -2;40187 -2;44217 -1;44460 -2;44674 -1;3\
    7407 -1;41597 -2;45404 -1;42136 -2;42993 -2;46228 -2;46327 -2;46657 -1;46775 -2;46853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13812 B15936.0;25932 B15936.1;29327 B15936.2;29327 B15936.3;34020 B15936.4;33230 B15936.5;3607\
    2 B15936.6;39109 B15936.7;40187 B15936.8;33230 B15936.9;39109 B15936.10;36072 B15936.11;40187 \
    B15936.12;44217 B15936.13;44460 B15936.14;44460 B15936.15;44674 B15936.16;37407 B15936.17;4159\
    7 B15936.18;41597 B15936.19;45404 B15936.20;42136 B15936.21;42993 B15936.22;46228 B15936.23;46\
    327 B15936.24;42136 B15936.25;46228 B15936.26;42993 B15936.27;46327 B15936.28;46657 B15936.29;\
    46775 B15936.30;46775 B15936.31;46853 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13809 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-389705) 33554432, degreeTerms% "13809 1;13811 -\
    1;26859 -1;29553 -1;31506 -1;34188 -1;33230 -1;36072 -1;39109 -1;40187 -1;38737 -1;39597 -2;40\
    691 -1;44217 -1;44460 -2;44674 -1;39447 -1;41697 -1;45305 -1;45557 -1;42136 -1;42993 -1;46228 \
    -1;46327 -1;46381 -1;46449 -2;46599 -1;46657 -1;46775 -2;46853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13811 B15936.33;26859 B15936.34;29553 B15936.35;31506 B15936.67;34188 B15936.37;33230 B15\
      936.5;36072 B15936.6;39109 B15936.7;40187 B15936.8;38737 B15936.78;39597 B15936.39;3959\
      7 B15936.40;40691 B15936.41;44217 B15936.13;44460 B15936.14;44460 B15936.15;44674 B15936\
      .16;39447 B15936.42;41697 B15936.43;45305 B15936.83;45557 B15936.45;42136 B15936.21;4299\
      3 B15936.22;46228 B15936.23;46327 B15936.24;46381 B15936.79;46449 B15936.47;46449 B15936\
      .48;46599 B15936.88;46657 B15936.29;46775 B15936.30;46775 B15936.31;46853 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13809 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-389705) 33554432, degreeTerms% "13809 1;13811 -\
    1;26859 -1;31506 -1;29553 -1;34188 -1;33230 -1;39109 -1;36072 -1;40187 -1;38737 -1;39597 -2;40\
    691 -1;44217 -1;44460 -2;44674 -1;39447 -1;45305 -1;41697 -1;45557 -1;42136 -1;46228 -1;42993 \
    -1;46327 -1;46381 -1;46449 -2;46599 -1;46657 -1;46775 -2;46853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13811 B15936.33;26859 B15936.34;29553 B15936.35;31506 B15936.67;34188 B15936.37;33230 B15\
      936.5;36072 B15936.6;39109 B15936.7;40187 B15936.8;38737 B15936.78;39597 B15936.39;3959\
      7 B15936.40;40691 B15936.41;44217 B15936.13;44460 B15936.14;44460 B15936.15;44674 B15936\
      .16;39447 B15936.42;41697 B15936.43;45305 B15936.83;45557 B15936.45;42136 B15936.21;4299\
      3 B15936.22;46228 B15936.23;46327 B15936.24;46381 B15936.79;46449 B15936.47;46449 B15936\
      .48;46599 B15936.88;46657 B15936.29;46775 B15936.30;46775 B15936.31;46853 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13809 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-781573) 8388608, degreeTerms% "13809 1;1381\
    0 -1;36805 -1;38597 -2;44963 -1;37407 -1;41597 -2;45404 -1;39447 -2;41697 -2;45305 -2;4555\
    7 -2;42136 -2;42993 -2;46228 -2;46327 -2;46381 -1;46449 -2;46599 -1;46657 -1;46775 -2;4685\
    3 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13810 B15936.0;36805 B15936.50;38597 B15936.51;38597 B15936.52;44963 B15936.53;37407 B159\
      36.17;41597 B15936.18;41597 B15936.19;45404 B15936.20;39447 B15936.42;41697 B15936.43;45\
      305 B15936.83;45557 B15936.45;42136 B15936.21;42993 B15936.22;46228 B15936.23;46327 B159\
      36.24;39447 B15936.54;45305 B15936.77;41697 B15936.56;45557 B15936.57;42136 B15936.25;46\
      228 B15936.26;42993 B15936.27;46327 B15936.28;46381 B15936.79;46449 B15936.47;46449 B159\
      36.48;46599 B15936.88;46657 B15936.29;46775 B15936.30;46775 B15936.31;46853 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13814 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-282417) 16777216, degreeTerms% "13814 1;13820 -\
    1;23072 -1;24014 -1;29331 -1;34022 -1;29549 -1;34186 -1;36074 -1;40189 -1;31511 -1;34191 -1;39\
    115 -1;40196 -1;39591 -1;40688 -1;44461 -1;44677 -1;38599 -1;44964 -1;41606 -1;45405 -1;41695 \
    -1;45556 -1;42995 -1;46328 -1;45332 -1;45559 -1;46249 -1;46330 -1;46448 -1;46599 -1;46776 -1;4\
    6854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13820 B15936.0;23072 B15936.58;24014 B15936.59;29331 B15936.2;34022 B15936.4;29549 B15936\
      .35;34186 B15936.37;36074 B15936.6;40189 B15936.8;31511 B15936.76;34191 B15936.61;39115 \
      B15936.10;40196 B15936.12;39591 B15936.39;40688 B15936.41;44461 B15936.14;44677 B15936.1\
      6;38599 B15936.51;44964 B15936.53;41606 B15936.18;45405 B15936.20;41695 B15936.43;45556 \
      B15936.45;42995 B15936.22;46328 B15936.24;45332 B15936.77;45559 B15936.57;46249 B15936.2\
      6;46330 B15936.28;46448 B15936.80;46599 B15936.81;46776 B15936.30;46854 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13814 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-32529) 1048576, degreeTerms% "13814 1;1381\
    9 -1;23074 -1;24014 -1;29336 -1;34022 -1;31501 -1;34186 -1;39111 -1;40189 -1;29558 -1;3419\
    1 -1;36084 -1;40196 -1;39593 -1;40688 -1;44465 -1;44677 -1;38606 -1;44964 -1;41624 -1;4540\
    5 -1;45299 -1;45556 -1;46231 -1;46328 -1;41715 -1;45559 -1;43007 -1;46330 -1;46449 -1;4659\
    9 -1;46778 -1;46854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13819 B15936.0;23074 B15936.66;24014 B15936.59;29336 B15936.3;34022 B15936.4;31501 B15936\
      .67;34186 B15936.37;39111 B15936.7;40189 B15936.8;29558 B15936.68;34191 B15936.61;36084 \
      B15936.11;40196 B15936.12;39593 B15936.40;40688 B15936.41;44465 B15936.15;44677 B15936.1\
      6;38606 B15936.52;44964 B15936.53;41624 B15936.19;45405 B15936.20;45299 B15936.83;45556 \
      B15936.45;46231 B15936.23;46328 B15936.24;41715 B15936.56;45559 B15936.57;43007 B15936.2\
      7;46330 B15936.28;46449 B15936.69;46599 B15936.81;46778 B15936.31;46854 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13814 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-919003) 67108864, degreeTerms% "13814 1;13818 -\
    1;25939 -1;29331 -1;29336 -1;34022 -1;33233 -1;36074 -1;39111 -1;40189 -1;33263 -1;39115 -1;36\
    084 -1;40196 -1;44219 -1;44461 -1;44465 -1;44677 -1;37415 -1;41606 -1;41624 -1;45405 -1;42139 \
    -1;42995 -1;46231 -1;46328 -1;42181 -1;46249 -1;43007 -1;46330 -1;46658 -1;46776 -1;46778 -1;4\
    6854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13818 B15936.0;25939 B15936.1;29331 B15936.2;29336 B15936.3;34022 B15936.4;33233 B15936.5;3607\
    4 B15936.6;39111 B15936.7;40189 B15936.8;33263 B15936.9;39115 B15936.10;36084 B15936.11;40196 \
    B15936.12;44219 B15936.13;44461 B15936.14;44465 B15936.15;44677 B15936.16;37415 B15936.17;4160\
    6 B15936.18;41624 B15936.19;45405 B15936.20;42139 B15936.21;42995 B15936.22;46231 B15936.23;46\
    328 B15936.24;42181 B15936.25;46249 B15936.26;43007 B15936.27;46330 B15936.28;46658 B15936.29;\
    46776 B15936.30;46778 B15936.31;46854 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13814 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-423851) 33554432, degreeTerms% "13814 1;13817 -\
    1;26851 -1;29549 -1;31501 -1;34186 -1;33233 -1;36074 -1;39111 -1;40189 -1;38724 -1;39591 -1;39\
    593 -1;40688 -1;44219 -1;44461 -1;44465 -1;44677 -1;39438 -1;41695 -1;45299 -1;45556 -1;42139 \
    -1;42995 -1;46231 -1;46328 -1;46366 -1;46448 -1;46449 -1;46599 -1;46658 -1;46776 -1;46778 -1;4\
    6854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13817 B15936.0;26851 B15936.34;29549 B15936.35;31501 B15936.67;34186 B15936.37;33233 B159\
      36.5;36074 B15936.6;39111 B15936.7;40189 B15936.8;38724 B15936.78;39591 B15936.39;39593 \
      B15936.40;40688 B15936.41;44219 B15936.13;44461 B15936.14;44465 B15936.15;44677 B15936.1\
      6;39438 B15936.42;41695 B15936.43;45299 B15936.83;45556 B15936.45;42139 B15936.21;42995 \
      B15936.22;46231 B15936.23;46328 B15936.24;46366 B15936.79;46448 B15936.80;46449 B15936.6\
      9;46599 B15936.81;46658 B15936.29;46776 B15936.30;46778 B15936.31;46854 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13814 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1333379) 67108864, degreeTerms% "13814 1;1\
    3816 -1;26868 -1;31511 -1;29558 -1;34191 -1;33263 -1;39115 -1;36084 -1;40196 -1;38724 -1;3\
    9591 -1;39593 -1;40688 -1;44219 -1;44461 -1;44465 -1;44677 -1;39468 -1;45332 -1;41715 -1;4\
    5559 -1;42181 -1;46249 -1;43007 -1;46330 -1;46366 -1;46448 -1;46449 -1;46599 -1;46658 -1;4\
    6776 -1;46778 -1;46854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13816 B15936.0;26868 B15936.72;31511 B15936.76;29558 B15936.68;34191 B15936.61;33263 B15936.9;\
    39115 B15936.10;36084 B15936.11;40196 B15936.12;38724 B15936.78;39591 B15936.39;39593 B15936.4\
    0;40688 B15936.41;44219 B15936.13;44461 B15936.14;44465 B15936.15;44677 B15936.16;39468 B15936\
    .54;45332 B15936.77;41715 B15936.56;45559 B15936.57;42181 B15936.25;46249 B15936.26;43007 B159\
    36.27;46330 B15936.28;46366 B15936.79;46448 B15936.80;46449 B15936.69;46599 B15936.81;46658 B1\
    5936.29;46776 B15936.30;46778 B15936.31;46854 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13814 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-224847) 8388608, degreeTerms% "13814 1;13815 -\
    1;36809 -1;38599 -1;38606 -1;44964 -1;37415 -1;41606 -1;41624 -1;45405 -1;39438 -1;41695 -1;45\
    299 -1;45556 -1;42139 -1;42995 -1;46231 -1;46328 -1;39468 -1;45332 -1;41715 -1;45559 -1;42181 \
    -1;46249 -1;43007 -1;46330 -1;46366 -1;46448 -1;46449 -1;46599 -1;46658 -1;46776 -1;46778 -1;4\
    6854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13815 B15936.0;36809 B15936.50;38599 B15936.51;38606 B15936.52;44964 B15936.53;37415 B159\
      36.17;41606 B15936.18;41624 B15936.19;45405 B15936.20;39438 B15936.42;41695 B15936.43;45\
      299 B15936.83;45556 B15936.45;42139 B15936.21;42995 B15936.22;46231 B15936.23;46328 B159\
      36.24;39468 B15936.54;45332 B15936.77;41715 B15936.56;45559 B15936.57;42181 B15936.25;46\
      249 B15936.26;43007 B15936.27;46330 B15936.28;46366 B15936.79;46448 B15936.80;46449 B159\
      36.69;46599 B15936.81;46658 B15936.29;46776 B15936.30;46778 B15936.31;46854 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13821 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-900511) 67108864, degreeTerms% "13821 1;13825 \
    -1;23075 -1;24015 -1;29346 -1;34025 -1;29554 -1;34189 -2;36090 -1;40199 -2;31507 -1;39120 -1;3\
    9590 -1;40687 -1;44468 -1;44678 -1;38609 -1;44965 -1;41635 -1;45406 -1;41713 -1;45558 -2;4301\
    4 -1;46331 -2;45329 -1;46254 -1;46447 -1;46598 -1;46779 -1;46855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13825 B15936.33;23075 B15936.58;24015 B15936.59;29346 B15936.2;34025 B15936.4;29554 B15936.35;\
    34189 B15936.37;36090 B15936.6;40199 B15936.8;31507 B15936.76;34189 B15936.61;39120 B15936.10;\
    40199 B15936.12;39590 B15936.39;40687 B15936.41;44468 B15936.14;44678 B15936.16;38609 B15936.5\
    1;44965 B15936.53;41635 B15936.63;45406 B15936.20;41713 B15936.43;45558 B15936.45;43014 B15936\
    .22;46331 B15936.24;45329 B15936.77;45558 B15936.57;46254 B15936.26;46331 B15936.28;46447 B159\
    36.80;46598 B15936.81;46779 B15936.30;46855 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13821 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-900511) 67108864, degreeTerms% "13821 1;13825 \
    -1;23075 -1;24015 -1;29346 -1;34025 -1;31507 -1;34189 -2;39120 -1;40199 -2;29554 -1;36090 -1;3\
    9590 -1;40687 -1;44468 -1;44678 -1;38609 -1;44965 -1;41635 -1;45406 -1;45329 -1;45558 -2;4625\
    4 -1;46331 -2;41713 -1;43014 -1;46447 -1;46598 -1;46779 -1;46855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13825 B15936.33;23075 B15936.58;24015 B15936.59;29346 B15936.2;34025 B15936.4;29554 B15936.35;\
    34189 B15936.37;36090 B15936.6;40199 B15936.8;31507 B15936.76;34189 B15936.61;39120 B15936.10;\
    40199 B15936.12;39590 B15936.39;40687 B15936.41;44468 B15936.14;44678 B15936.16;38609 B15936.5\
    1;44965 B15936.53;41635 B15936.63;45406 B15936.20;41713 B15936.43;45558 B15936.45;43014 B15936\
    .22;46331 B15936.24;45329 B15936.77;45558 B15936.57;46254 B15936.26;46331 B15936.28;46447 B159\
    36.80;46598 B15936.81;46779 B15936.30;46855 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13821 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-125057) 33554432, degreeTerms% "13821 1;13824 \
    -1;25957 -1;29346 -2;34025 -1;33284 -2;36090 -2;39120 -2;40199 -2;44225 -1;44468 -2;44678 -1;3\
    7439 -1;41635 -2;45406 -1;42202 -2;43014 -2;46254 -2;46331 -2;46659 -1;46779 -2;46855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13824 B15936.0;25957 B15936.1;29346 B15936.2;29346 B15936.3;34025 B15936.4;33284 B15936.5;3609\
    0 B15936.6;39120 B15936.7;40199 B15936.8;33284 B15936.9;39120 B15936.10;36090 B15936.11;40199 \
    B15936.12;44225 B15936.13;44468 B15936.14;44468 B15936.15;44678 B15936.16;37439 B15936.17;4163\
    5 B15936.63;41635 B15936.74;45406 B15936.20;42202 B15936.21;43014 B15936.22;46254 B15936.23;46\
    331 B15936.24;42202 B15936.25;46254 B15936.26;43014 B15936.27;46331 B15936.28;46659 B15936.29;\
    46779 B15936.30;46779 B15936.31;46855 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13821 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1346815) 67108864, degreeTerms% "13821 1;1\
    3823 -1;26860 -1;29554 -1;31507 -1;34189 -1;33284 -1;36090 -1;39120 -1;40199 -1;38722 -1;3\
    9590 -2;40687 -1;44225 -1;44468 -2;44678 -1;39459 -1;41713 -1;45329 -1;45558 -1;42202 -1;4\
    3014 -1;46254 -1;46331 -1;46364 -1;46447 -2;46598 -1;46659 -1;46779 -2;46855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13823 B15936.33;26860 B15936.34;29554 B15936.35;31507 B15936.67;34189 B15936.37;33284 B15\
      936.5;36090 B15936.6;39120 B15936.7;40199 B15936.8;38722 B15936.78;39590 B15936.39;3959\
      0 B15936.40;40687 B15936.41;44225 B15936.13;44468 B15936.14;44468 B15936.15;44678 B15936\
      .16;39459 B15936.42;41713 B15936.43;45329 B15936.83;45558 B15936.45;42202 B15936.21;4301\
      4 B15936.22;46254 B15936.23;46331 B15936.24;46364 B15936.79;46447 B15936.80;46447 B15936\
      .69;46598 B15936.81;46659 B15936.29;46779 B15936.30;46779 B15936.31;46855 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16048
end
end

/- ENReplay.Batches.Degree.B0251 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16064


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13821 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1346815) 67108864, degreeTerms% "13821 1;13823 \
    -1;26860 -1;31507 -1;29554 -1;34189 -1;33284 -1;39120 -1;36090 -1;40199 -1;38722 -1;39590 -2;4\
    0687 -1;44225 -1;44468 -2;44678 -1;39459 -1;45329 -1;41713 -1;45558 -1;42202 -1;46254 -1;4301\
    4 -1;46331 -1;46364 -1;46447 -2;46598 -1;46659 -1;46779 -2;46855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13823 B15936.33;26860 B15936.34;29554 B15936.35;31507 B15936.67;34189 B15936.37;33284 B15\
      936.5;36090 B15936.6;39120 B15936.7;40199 B15936.8;38722 B15936.78;39590 B15936.39;3959\
      0 B15936.40;40687 B15936.41;44225 B15936.13;44468 B15936.14;44468 B15936.15;44678 B15936\
      .16;39459 B15936.42;41713 B15936.43;45329 B15936.83;45558 B15936.45;42202 B15936.21;4301\
      4 B15936.22;46254 B15936.23;46331 B15936.24;46364 B15936.79;46447 B15936.80;46447 B15936\
      .69;46598 B15936.81;46659 B15936.29;46779 B15936.30;46779 B15936.31;46855 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13821 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (16691) 16777216, degreeTerms% "13821 1;13822 -1;\
    36816 -1;38609 -2;44965 -1;37439 -1;41635 -2;45406 -1;39459 -2;41713 -2;45329 -2;45558 -2;4220\
    2 -2;43014 -2;46254 -2;46331 -2;46364 -1;46447 -2;46598 -1;46659 -1;46779 -2;46855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13822 B15936.0;36816 B15936.50;38609 B15936.51;38609 B15936.52;44965 B15936.53;37439 B159\
      36.17;41635 B15936.63;41635 B15936.74;45406 B15936.20;39459 B15936.42;41713 B15936.43;45\
      329 B15936.83;45558 B15936.45;42202 B15936.21;43014 B15936.22;46254 B15936.23;46331 B159\
      36.24;39459 B15936.54;45329 B15936.77;41713 B15936.56;45558 B15936.57;42202 B15936.25;46\
      254 B15936.26;43014 B15936.27;46331 B15936.28;46364 B15936.79;46447 B15936.80;46447 B159\
      36.69;46598 B15936.81;46659 B15936.29;46779 B15936.30;46779 B15936.31;46855 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13826 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1021143) 67108864, degreeTerms% "13826 1;13\
    832 -1;23076 -1;24016 -1;29413 -1;34195 -1;29425 -1;34208 -1;35960 -1;40200 -1;31550 -1;34\
    470 -1;39605 -1;40693 -1;39630 -1;40712 -1;44472 -1;44679 -1;38404 -1;44976 -1;41264 -1;45\
    456 -1;41319 -1;45470 -1;42399 -1;46256 -1;45644 -1;45905 -1;46465 -1;46675 -1;46472 -1;46\
    689 -1;46864 -1;47014 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13832 B15936.89;23076 B15936.90;24016 B15936.91;29413 B15936.92;34195 B15936.93;29425 B15936.9\
    4;34208 B15936.95;35960 B15936.96;40200 B15936.97;31550 B15936.98;34470 B15936.99;39605 B15936\
    .100;40693 B15936.101;39630 B15936.102;40712 B15936.103;44472 B15936.104;44679 B15936.105;3840\
    4 B15936.106;44976 B15936.107;41264 B15936.108;45456 B15936.109;41319 B15936.110;45470 B15936.\
    111;42399 B15936.112;46256 B15936.113;45644 B15936.114;45905 B15936.115;46465 B15936.116;4667\
    5 B15936.117;46472 B15936.118;46689 B15936.119;46864 B15936.120;47014 B15936.121"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13826 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-976157) 67108864, degreeTerms% "13826 1;13831 -\
    1;23352 -1;24016 -1;31811 -1;34195 -1;31837 -1;34208 -1;39824 -1;40200 -1;31918 -1;34470 -1;40\
    050 -1;40693 -1;40067 -1;40712 -1;44598 -1;44679 -1;43959 -1;44976 -1;45171 -1;45456 -1;45226 \
    -1;45470 -1;45736 -1;46256 -1;45781 -1;45905 -1;46600 -1;46675 -1;46609 -1;46689 -1;46926 -1;4\
    7014 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13831 B15936.89;23352 B15936.122;24016 B15936.91;31811 B15936.123;34195 B15936.93;31837 B\
      15936.124;34208 B15936.95;39824 B15936.125;40200 B15936.97;31918 B15936.126;34470 B15936\
      .99;40050 B15936.127;40693 B15936.101;40067 B15936.128;40712 B15936.103;44598 B15936.129\
      \x3b44679 B15936.105;43959 B15936.130;44976 B15936.107;45171 B15936.131;45456 B15936.109\
      \x3b45226 B15936.132;45470 B15936.111;45736 B15936.133;46256 B15936.113;45781 B15936.134\
      \x3b45905 B15936.115;46600 B15936.135;46675 B15936.117;46609 B15936.136;46689 B15936.119\
      \x3b46926 B15936.137;47014 B15936.121"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13826 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-864161) 33554432, degreeTerms% "13826 1;13830 -\
    1;26216 -1;29413 -1;31811 -1;34195 -1;29950 -1;35960 -1;39824 -1;40200 -1;37139 -1;39605 -1;40\
    050 -1;40693 -1;41512 -1;44472 -1;44598 -1;44679 -1;33674 -1;41264 -1;45171 -1;45456 -1;36423 \
    -1;42399 -1;45736 -1;46256 -1;42236 -1;46465 -1;46600 -1;46675 -1;43103 -1;46864 -1;46926 -1;4\
    7014 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13830 B15936.89;26216 B15936.138;29413 B15936.92;31811 B15936.123;34195 B15936.93;29950 B\
      15936.139;35960 B15936.96;39824 B15936.125;40200 B15936.97;37139 B15936.140;39605 B15936\
      .100;40050 B15936.127;40693 B15936.101;41512 B15936.141;44472 B15936.104;44598 B15936.12\
      9;44679 B15936.105;33674 B15936.142;41264 B15936.108;45171 B15936.131;45456 B15936.109;3\
      6423 B15936.143;42399 B15936.112;45736 B15936.133;46256 B15936.113;42236 B15936.144;4646\
      5 B15936.116;46600 B15936.135;46675 B15936.117;43103 B15936.145;46864 B15936.120;46926 B\
      15936.137;47014 B15936.121"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13826 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-582017) 33554432, degreeTerms% "13826 1;13829 -\
    1;26261 -1;29425 -1;31837 -1;34208 -1;29950 -1;35960 -1;39824 -1;40200 -1;37195 -1;39630 -1;40\
    067 -1;40712 -1;41512 -1;44472 -1;44598 -1;44679 -1;33730 -1;41319 -1;45226 -1;45470 -1;36423 \
    -1;42399 -1;45736 -1;46256 -1;42268 -1;46472 -1;46609 -1;46689 -1;43103 -1;46864 -1;46926 -1;4\
    7014 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13829 B15936.89;26261 B15936.146;29425 B15936.94;31837 B15936.124;34208 B15936.95;29950 B\
      15936.139;35960 B15936.96;39824 B15936.125;40200 B15936.97;37195 B15936.147;39630 B15936\
      .102;40067 B15936.128;40712 B15936.103;41512 B15936.141;44472 B15936.104;44598 B15936.12\
      9;44679 B15936.105;33730 B15936.148;41319 B15936.110;45226 B15936.132;45470 B15936.111;3\
      6423 B15936.143;42399 B15936.112;45736 B15936.133;46256 B15936.113;42268 B15936.149;4647\
      2 B15936.118;46609 B15936.136;46689 B15936.119;43103 B15936.145;46864 B15936.120;46926 B\
      15936.137;47014 B15936.121"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13826 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-470523) 33554432, degreeTerms% "13826 1;13828 -\
    1;30348 -1;31550 -1;31918 -1;34470 -1;37139 -1;39605 -1;40050 -1;40693 -1;37195 -1;39630 -1;40\
    067 -1;40712 -1;41512 -1;44472 -1;44598 -1;44679 -1;39937 -1;45644 -1;45781 -1;45905 -1;42236 \
    -1;46465 -1;46600 -1;46675 -1;42268 -1;46472 -1;46609 -1;46689 -1;43103 -1;46864 -1;46926 -1;4\
    7014 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13828 B15936.89;30348 B15936.150;31550 B15936.98;31918 B15936.126;34470 B15936.99;37139 B15936\
    .140;39605 B15936.100;40050 B15936.127;40693 B15936.101;37195 B15936.147;39630 B15936.102;4006\
    7 B15936.128;40712 B15936.103;41512 B15936.141;44472 B15936.104;44598 B15936.129;44679 B15936.\
    105;39937 B15936.151;45644 B15936.114;45781 B15936.134;45905 B15936.115;42236 B15936.144;4646\
    5 B15936.116;46600 B15936.135;46675 B15936.117;42268 B15936.149;46472 B15936.118;46609 B15936.\
    136;46689 B15936.119;43103 B15936.145;46864 B15936.120;46926 B15936.137;47014 B15936.121"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13826 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-722027) 33554432, degreeTerms% "13826 1;13827 -\
    1;31001 -1;38404 -1;43959 -1;44976 -1;33674 -1;41264 -1;45171 -1;45456 -1;33730 -1;41319 -1;45\
    226 -1;45470 -1;36423 -1;42399 -1;45736 -1;46256 -1;39937 -1;45644 -1;45781 -1;45905 -1;42236 \
    -1;46465 -1;46600 -1;46675 -1;42268 -1;46472 -1;46609 -1;46689 -1;43103 -1;46864 -1;46926 -1;4\
    7014 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13827 B15936.89;31001 B15936.152;38404 B15936.106;43959 B15936.130;44976 B15936.107;33674 B159\
    36.142;41264 B15936.108;45171 B15936.131;45456 B15936.109;33730 B15936.148;41319 B15936.110;45\
    226 B15936.132;45470 B15936.111;36423 B15936.143;42399 B15936.112;45736 B15936.133;46256 B1593\
    6.113;39937 B15936.151;45644 B15936.114;45781 B15936.134;45905 B15936.115;42236 B15936.144;464\
    65 B15936.116;46600 B15936.135;46675 B15936.117;42268 B15936.149;46472 B15936.118;46609 B15936\
    .136;46689 B15936.119;43103 B15936.145;46864 B15936.120;46926 B15936.137;47014 B15936.121"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13833 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2501513) 67108864, degreeTerms% "13833 1;13838 \
    -1;23077 -1;24017 -1;29414 -2;34196 -2;35961 -1;40201 -1;31551 -1;34471 -1;39607 -2;40695 -2;4\
    4473 -1;44680 -1;38405 -1;44977 -1;41269 -2;45457 -2;42403 -1;46257 -1;45645 -1;45906 -1;4646\
    6 -2;46676 -2;46865 -1;47015 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13838 B15936.89;23077 B15936.90;24017 B15936.91;29414 B15936.92;34196 B15936.93;29414 B15936.9\
    4;34196 B15936.95;35961 B15936.96;40201 B15936.97;31551 B15936.98;34471 B15936.99;39607 B15936\
    .100;40695 B15936.101;39607 B15936.102;40695 B15936.103;44473 B15936.104;44680 B15936.105;3840\
    5 B15936.106;44977 B15936.107;41269 B15936.108;45457 B15936.109;41269 B15936.110;45457 B15936.\
    111;42403 B15936.112;46257 B15936.113;45645 B15936.114;45906 B15936.115;46466 B15936.153;4667\
    6 B15936.117;46466 B15936.118;46676 B15936.119;46865 B15936.154;47015 B15936.121"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13833 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2596977) 67108864, degreeTerms% "13833 1;13837 \
    -1;23353 -1;24017 -1;31815 -2;34196 -2;39825 -1;40201 -1;31919 -1;34471 -1;40052 -2;40695 -2;4\
    4599 -1;44680 -1;43960 -1;44977 -1;45176 -2;45457 -2;45739 -1;46257 -1;45782 -1;45906 -1;4660\
    1 -2;46676 -2;46927 -1;47015 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13837 B15936.89;23353 B15936.122;24017 B15936.91;31815 B15936.123;34196 B15936.93;31815 B\
      15936.124;34196 B15936.95;39825 B15936.125;40201 B15936.97;31919 B15936.126;34471 B15936\
      .99;40052 B15936.127;40695 B15936.101;40052 B15936.128;40695 B15936.103;44599 B15936.129\
      \x3b44680 B15936.105;43960 B15936.130;44977 B15936.107;45176 B15936.131;45457 B15936.109\
      \x3b45176 B15936.132;45457 B15936.111;45739 B15936.133;46257 B15936.113;45782 B15936.134\
      \x3b45906 B15936.115;46601 B15936.155;46676 B15936.117;46601 B15936.136;46676 B15936.119\
      \x3b46927 B15936.137;47015 B15936.121"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13833 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-361351) 16777216, degreeTerms% "13833 1;13\
    836 -1;26221 -1;29414 -1;31815 -1;34196 -1;29954 -1;35961 -1;39825 -1;40201 -1;37146 -1;39\
    607 -1;40052 -1;40695 -1;41515 -1;44473 -1;44599 -1;44680 -1;33681 -1;41269 -1;45176 -1;45\
    457 -1;36426 -1;42403 -1;45739 -1;46257 -1;42241 -1;46466 -1;46601 -1;46676 -1;43106 -1;46\
    865 -1;46927 -1;47015 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13836 B15936.156;26221 B15936.138;29414 B15936.92;31815 B15936.123;34196 B15936.93;29954 B1593\
    6.139;35961 B15936.96;39825 B15936.125;40201 B15936.97;37146 B15936.140;39607 B15936.100;4005\
    2 B15936.127;40695 B15936.101;41515 B15936.141;44473 B15936.104;44599 B15936.129;44680 B15936.\
    105;33681 B15936.142;41269 B15936.108;45176 B15936.131;45457 B15936.109;36426 B15936.143;4240\
    3 B15936.112;45739 B15936.133;46257 B15936.113;42241 B15936.144;46466 B15936.153;46601 B15936.\
    155;46676 B15936.117;43106 B15936.145;46865 B15936.154;46927 B15936.137;47015 B15936.121"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-361351) 16777216, degreeTerms% "13833 1;13\
    836 -1;26221 -1;29414 -1;31815 -1;34196 -1;29954 -1;35961 -1;39825 -1;40201 -1;37146 -1;39\
    607 -1;40052 -1;40695 -1;41515 -1;44473 -1;44599 -1;44680 -1;33681 -1;41269 -1;45176 -1;45\
    457 -1;36426 -1;42403 -1;45739 -1;46257 -1;42241 -1;46466 -1;46601 -1;46676 -1;43106 -1;46\
    865 -1;46927 -1;47015 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13833 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-850537) 67108864, degreeTerms% "13833 1;13835 \
    -1;30349 -1;31551 -1;31919 -1;34471 -1;37146 -2;39607 -2;40052 -2;40695 -2;41515 -1;44473 -1;4\
    4599 -1;44680 -1;39939 -1;45645 -1;45782 -1;45906 -1;42241 -2;46466 -2;46601 -2;46676 -2;4310\
    6 -1;46865 -1;46927 -1;47015 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13835 B15936.89;30349 B15936.150;31551 B15936.98;31919 B15936.126;34471 B15936.99;37146 B15936\
    .140;39607 B15936.100;40052 B15936.127;40695 B15936.101;37146 B15936.147;39607 B15936.102;4005\
    2 B15936.128;40695 B15936.103;41515 B15936.141;44473 B15936.104;44599 B15936.129;44680 B15936.\
    105;39939 B15936.151;45645 B15936.114;45782 B15936.134;45906 B15936.115;42241 B15936.144;4646\
    6 B15936.153;46601 B15936.155;46676 B15936.117;42241 B15936.149;46466 B15936.118;46601 B15936.\
    136;46676 B15936.119;43106 B15936.145;46865 B15936.154;46927 B15936.137;47015 B15936.121"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13833 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-342615) 33554432, degreeTerms% "13833 1;13834 \
    -1;31004 -1;38405 -1;43960 -1;44977 -1;33681 -2;41269 -2;45176 -2;45457 -2;36426 -1;42403 -1;4\
    5739 -1;46257 -1;39939 -1;45645 -1;45782 -1;45906 -1;42241 -2;46466 -2;46601 -2;46676 -2;4310\
    6 -1;46865 -1;46927 -1;47015 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13834 B15936.89;31004 B15936.152;38405 B15936.106;43960 B15936.130;44977 B15936.107;33681 B159\
    36.142;41269 B15936.108;45176 B15936.131;45457 B15936.109;33681 B15936.148;41269 B15936.110;45\
    176 B15936.132;45457 B15936.111;36426 B15936.143;42403 B15936.112;45739 B15936.133;46257 B1593\
    6.113;39939 B15936.151;45645 B15936.114;45782 B15936.134;45906 B15936.115;42241 B15936.144;464\
    66 B15936.153;46601 B15936.155;46676 B15936.117;42241 B15936.149;46466 B15936.118;46601 B15936\
    .136;46676 B15936.119;43106 B15936.145;46865 B15936.154;46927 B15936.137;47015 B15936.121"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13839 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-338499) 33554432, degreeTerms% "13839 1;13\
    845 -1;23078 -1;24018 -1;29415 -1;34197 -1;29426 -1;34209 -1;35963 -1;40203 -1;31542 -1;34\
    461 -1;39606 -1;40694 -1;39619 -1;40704 -1;44474 -1;44681 -1;38406 -1;44978 -1;41272 -1;45\
    460 -1;41322 -1;45473 -1;42409 -1;46260 -1;45627 -1;45896 -1;46467 -1;46677 -1;46473 -1;46\
    690 -1;46866 -1;47016 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13845 B15936.89;23078 B15936.90;24018 B15936.91;29415 B15936.92;34197 B15936.93;29426 B15936.9\
    4;34209 B15936.95;35963 B15936.96;40203 B15936.97;31542 B15936.98;34461 B15936.99;39606 B15936\
    .100;40694 B15936.101;39619 B15936.102;40704 B15936.103;44474 B15936.104;44681 B15936.105;3840\
    6 B15936.106;44978 B15936.107;41272 B15936.108;45460 B15936.109;41322 B15936.110;45473 B15936.\
    111;42409 B15936.112;46260 B15936.113;45627 B15936.114;45896 B15936.115;46467 B15936.153;4667\
    7 B15936.117;46473 B15936.118;46690 B15936.119;46866 B15936.154;47016 B15936.121"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13839 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-761607) 67108864, degreeTerms% "13839 1;13\
    844 -1;23354 -1;24018 -1;31816 -1;34197 -1;31838 -1;34209 -1;39826 -1;40203 -1;31915 -1;34\
    461 -1;40051 -1;40694 -1;40060 -1;40704 -1;44600 -1;44681 -1;43961 -1;44978 -1;45178 -1;45\
    460 -1;45228 -1;45473 -1;45743 -1;46260 -1;45775 -1;45896 -1;46601 -1;46677 -1;46610 -1;46\
    690 -1;46928 -1;47016 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13844 B15936.89;23354 B15936.122;24018 B15936.91;31816 B15936.123;34197 B15936.93;31838 B\
      15936.124;34209 B15936.95;39826 B15936.125;40203 B15936.97;31915 B15936.126;34461 B15936\
      .99;40051 B15936.127;40694 B15936.101;40060 B15936.128;40704 B15936.103;44600 B15936.129\
      \x3b44681 B15936.105;43961 B15936.130;44978 B15936.107;45178 B15936.131;45460 B15936.109\
      \x3b45228 B15936.132;45473 B15936.111;45743 B15936.133;46260 B15936.113;45775 B15936.134\
      \x3b45896 B15936.115;46601 B15936.135;46677 B15936.117;46610 B15936.157;46690 B15936.119\
      \x3b46928 B15936.137;47016 B15936.121"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16080


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13839 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-436869) 67108864, degreeTerms% "13839 1;13843 -\
    1;26223 -1;29415 -1;31816 -1;34197 -1;29959 -1;35963 -1;39826 -1;40203 -1;37143 -1;39606 -1;40\
    051 -1;40694 -1;41518 -1;44474 -1;44600 -1;44681 -1;33684 -1;41272 -1;45178 -1;45460 -1;36431 \
    -1;42409 -1;45743 -1;46260 -1;42241 -1;46467 -1;46601 -1;46677 -1;43112 -1;46866 -1;46928 -1;4\
    7016 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13843 B15936.89;26223 B15936.138;29415 B15936.92;31816 B15936.123;34197 B15936.93;29959 B\
      15936.139;35963 B15936.96;39826 B15936.125;40203 B15936.97;37143 B15936.140;39606 B15936\
      .100;40051 B15936.127;40694 B15936.101;41518 B15936.141;44474 B15936.104;44600 B15936.12\
      9;44681 B15936.105;33684 B15936.142;41272 B15936.108;45178 B15936.131;45460 B15936.109;3\
      6431 B15936.143;42409 B15936.112;45743 B15936.133;46260 B15936.113;42241 B15936.158;4646\
      7 B15936.153;46601 B15936.135;46677 B15936.117;43112 B15936.145;46866 B15936.154;46928 B\
      15936.137;47016 B15936.121"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13839 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1280513) 67108864, degreeTerms% "13839 1;13\
    842 -1;26263 -1;29426 -1;31838 -1;34209 -1;29959 -1;35963 -1;39826 -1;40203 -1;37180 -1;39\
    619 -1;40060 -1;40704 -1;41518 -1;44474 -1;44600 -1;44681 -1;33733 -1;41322 -1;45228 -1;45\
    473 -1;36431 -1;42409 -1;45743 -1;46260 -1;42270 -1;46473 -1;46610 -1;46690 -1;43112 -1;46\
    866 -1;46928 -1;47016 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13842 B15936.89;26263 B15936.146;29426 B15936.94;31838 B15936.124;34209 B15936.95;29959 B\
      15936.139;35963 B15936.96;39826 B15936.125;40203 B15936.97;37180 B15936.147;39619 B15936\
      .102;40060 B15936.128;40704 B15936.103;41518 B15936.141;44474 B15936.104;44600 B15936.12\
      9;44681 B15936.105;33733 B15936.148;41322 B15936.110;45228 B15936.132;45473 B15936.111;3\
      6431 B15936.143;42409 B15936.112;45743 B15936.133;46260 B15936.113;42270 B15936.149;4647\
      3 B15936.118;46610 B15936.157;46690 B15936.119;43112 B15936.145;46866 B15936.154;46928 B\
      15936.137;47016 B15936.121"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13839 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-647239) 33554432, degreeTerms% "13839 1;13841 -\
    1;30327 -1;31542 -1;31915 -1;34461 -1;37143 -1;39606 -1;40051 -1;40694 -1;37180 -1;39619 -1;40\
    060 -1;40704 -1;41518 -1;44474 -1;44600 -1;44681 -1;39928 -1;45627 -1;45775 -1;45896 -1;42241 \
    -1;46467 -1;46601 -1;46677 -1;42270 -1;46473 -1;46610 -1;46690 -1;43112 -1;46866 -1;46928 -1;4\
    7016 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13841 B15936.89;30327 B15936.150;31542 B15936.98;31915 B15936.126;34461 B15936.99;37143 B15936\
    .140;39606 B15936.100;40051 B15936.127;40694 B15936.101;37180 B15936.147;39619 B15936.102;4006\
    0 B15936.128;40704 B15936.103;41518 B15936.141;44474 B15936.104;44600 B15936.129;44681 B15936.\
    105;39928 B15936.151;45627 B15936.114;45775 B15936.134;45896 B15936.115;42241 B15936.158;4646\
    7 B15936.153;46601 B15936.135;46677 B15936.117;42270 B15936.149;46473 B15936.118;46610 B15936.\
    157;46690 B15936.119;43112 B15936.145;46866 B15936.154;46928 B15936.137;47016 B15936.121"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13839 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-321443) 16777216, degreeTerms% "13839 1;13840 -\
    1;31007 -1;38406 -1;43961 -1;44978 -1;33684 -1;41272 -1;45178 -1;45460 -1;33733 -1;41322 -1;45\
    228 -1;45473 -1;36431 -1;42409 -1;45743 -1;46260 -1;39928 -1;45627 -1;45775 -1;45896 -1;42241 \
    -1;46467 -1;46601 -1;46677 -1;42270 -1;46473 -1;46610 -1;46690 -1;43112 -1;46866 -1;46928 -1;4\
    7016 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13840 B15936.89;31007 B15936.152;38406 B15936.106;43961 B15936.130;44978 B15936.107;33684 B159\
    36.142;41272 B15936.108;45178 B15936.131;45460 B15936.109;33733 B15936.148;41322 B15936.110;45\
    228 B15936.132;45473 B15936.111;36431 B15936.143;42409 B15936.112;45743 B15936.133;46260 B1593\
    6.113;39928 B15936.151;45627 B15936.114;45775 B15936.134;45896 B15936.115;42241 B15936.158;464\
    67 B15936.153;46601 B15936.135;46677 B15936.117;42270 B15936.149;46473 B15936.118;46610 B15936\
    .157;46690 B15936.119;43112 B15936.145;46866 B15936.154;46928 B15936.137;47016 B15936.121"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13846 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-208639) 67108864, degreeTerms% "13846 1;13852 -\
    1;23079 -1;24019 -1;29416 -1;34199 -1;29427 -1;34211 -1;35962 -1;40204 -1;31552 -1;34473 -1;39\
    609 -1;40696 -1;39632 -1;40714 -1;44475 -1;44682 -1;38396 -1;44967 -1;41270 -1;45459 -1;41320 \
    -1;45472 -1;42407 -1;46259 -1;45636 -1;45907 -1;46468 -1;46678 -1;46474 -1;46691 -1;46867 -1;4\
    7017 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13852 B15936.89;23079 B15936.90;24019 B15936.91;29416 B15936.92;34199 B15936.93;29427 B15936.9\
    4;34211 B15936.95;35962 B15936.96;40204 B15936.97;31552 B15936.98;34473 B15936.99;39609 B15936\
    .100;40696 B15936.101;39632 B15936.102;40714 B15936.103;44475 B15936.104;44682 B15936.105;3839\
    6 B15936.106;44967 B15936.107;41270 B15936.108;45459 B15936.109;41320 B15936.110;45472 B15936.\
    111;42407 B15936.112;46259 B15936.113;45636 B15936.114;45907 B15936.115;46468 B15936.153;4667\
    8 B15936.117;46474 B15936.118;46691 B15936.119;46867 B15936.154;47017 B15936.121"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13846 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (118953) 33554432, degreeTerms% "13846 1;1385\
    1 -1;23355 -1;24019 -1;31817 -1;34199 -1;31839 -1;34211 -1;39827 -1;40204 -1;31920 -1;3447\
    3 -1;40053 -1;40696 -1;40068 -1;40714 -1;44601 -1;44682 -1;43950 -1;44967 -1;45177 -1;4545\
    9 -1;45227 -1;45472 -1;45742 -1;46259 -1;45783 -1;45907 -1;46602 -1;46678 -1;46611 -1;4669\
    1 -1;46929 -1;47017 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13851 B15936.89;23355 B15936.122;24019 B15936.91;31817 B15936.123;34199 B15936.93;31839 B\
      15936.124;34211 B15936.95;39827 B15936.125;40204 B15936.97;31920 B15936.126;34473 B15936\
      .99;40053 B15936.127;40696 B15936.101;40068 B15936.128;40714 B15936.103;44601 B15936.129\
      \x3b44682 B15936.105;43950 B15936.130;44967 B15936.107;45177 B15936.131;45459 B15936.109\
      \x3b45227 B15936.132;45472 B15936.111;45742 B15936.133;46259 B15936.113;45783 B15936.134\
      \x3b45907 B15936.115;46602 B15936.135;46678 B15936.117;46611 B15936.136;46691 B15936.119\
      \x3b46929 B15936.137;47017 B15936.121"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13846 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-416687) 33554432, degreeTerms% "13846 1;13850 -\
    1;26222 -1;29416 -1;31817 -1;34199 -1;29958 -1;35962 -1;39827 -1;40204 -1;37147 -1;39609 -1;40\
    053 -1;40696 -1;41520 -1;44475 -1;44601 -1;44682 -1;33678 -1;41270 -1;45177 -1;45459 -1;36429 \
    -1;42407 -1;45742 -1;46259 -1;42238 -1;46468 -1;46602 -1;46678 -1;43109 -1;46867 -1;46929 -1;4\
    7017 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13850 B15936.89;26222 B15936.138;29416 B15936.92;31817 B15936.123;34199 B15936.93;29958 B\
      15936.139;35962 B15936.96;39827 B15936.125;40204 B15936.97;37147 B15936.140;39609 B15936\
      .100;40053 B15936.127;40696 B15936.101;41520 B15936.141;44475 B15936.104;44601 B15936.12\
      9;44682 B15936.105;33678 B15936.142;41270 B15936.108;45177 B15936.131;45459 B15936.109;3\
      6429 B15936.143;42407 B15936.112;45742 B15936.133;46259 B15936.113;42238 B15936.144;4646\
      8 B15936.153;46602 B15936.135;46678 B15936.117;43109 B15936.145;46867 B15936.154;46929 B\
      15936.137;47017 B15936.121"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13846 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-40173) 33554432, degreeTerms% "13846 1;1384\
    9 -1;26262 -1;29427 -1;31839 -1;34211 -1;29958 -1;35962 -1;39827 -1;40204 -1;37196 -1;3963\
    2 -1;40068 -1;40714 -1;41520 -1;44475 -1;44601 -1;44682 -1;33715 -1;41320 -1;45227 -1;4547\
    2 -1;36429 -1;42407 -1;45742 -1;46259 -1;42256 -1;46474 -1;46611 -1;46691 -1;43109 -1;4686\
    7 -1;46929 -1;47017 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13849 B15936.89;26262 B15936.146;29427 B15936.94;31839 B15936.124;34211 B15936.95;29958 B\
      15936.139;35962 B15936.96;39827 B15936.125;40204 B15936.97;37196 B15936.147;39632 B15936\
      .102;40068 B15936.128;40714 B15936.103;41520 B15936.141;44475 B15936.104;44601 B15936.12\
      9;44682 B15936.105;33715 B15936.148;41320 B15936.110;45227 B15936.132;45472 B15936.111;3\
      6429 B15936.143;42407 B15936.112;45742 B15936.133;46259 B15936.113;42256 B15936.149;4647\
      4 B15936.118;46611 B15936.136;46691 B15936.119;43109 B15936.145;46867 B15936.154;46929 B\
      15936.137;47017 B15936.121"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13846 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-103561) 16777216, degreeTerms% "13846 1;13848 -\
    1;30350 -1;31552 -1;31920 -1;34473 -1;37147 -1;39609 -1;40053 -1;40696 -1;37196 -1;39632 -1;40\
    068 -1;40714 -1;41520 -1;44475 -1;44601 -1;44682 -1;39899 -1;45636 -1;45783 -1;45907 -1;42238 \
    -1;46468 -1;46602 -1;46678 -1;42256 -1;46474 -1;46611 -1;46691 -1;43109 -1;46867 -1;46929 -1;4\
    7017 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13848 B15936.89;30350 B15936.150;31552 B15936.98;31920 B15936.126;34473 B15936.99;37147 B15936\
    .140;39609 B15936.100;40053 B15936.127;40696 B15936.101;37196 B15936.147;39632 B15936.102;4006\
    8 B15936.128;40714 B15936.103;41520 B15936.141;44475 B15936.104;44601 B15936.129;44682 B15936.\
    105;39899 B15936.151;45636 B15936.114;45783 B15936.134;45907 B15936.115;42238 B15936.144;4646\
    8 B15936.153;46602 B15936.135;46678 B15936.117;42256 B15936.149;46474 B15936.118;46611 B15936.\
    136;46691 B15936.119;43109 B15936.145;46867 B15936.154;46929 B15936.137;47017 B15936.121"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13846 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-419677) 33554432, degreeTerms% "13846 1;13847 -\
    1;30979 -1;38396 -1;43950 -1;44967 -1;33678 -1;41270 -1;45177 -1;45459 -1;33715 -1;41320 -1;45\
    227 -1;45472 -1;36429 -1;42407 -1;45742 -1;46259 -1;39899 -1;45636 -1;45783 -1;45907 -1;42238 \
    -1;46468 -1;46602 -1;46678 -1;42256 -1;46474 -1;46611 -1;46691 -1;43109 -1;46867 -1;46929 -1;4\
    7017 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13847 B15936.89;30979 B15936.152;38396 B15936.106;43950 B15936.130;44967 B15936.107;33678 B159\
    36.142;41270 B15936.108;45177 B15936.131;45459 B15936.109;33715 B15936.148;41320 B15936.110;45\
    227 B15936.132;45472 B15936.111;36429 B15936.143;42407 B15936.112;45742 B15936.133;46259 B1593\
    6.113;39899 B15936.151;45636 B15936.114;45783 B15936.134;45907 B15936.115;42238 B15936.144;464\
    68 B15936.153;46602 B15936.135;46678 B15936.117;42256 B15936.149;46474 B15936.118;46611 B15936\
    .136;46691 B15936.119;43109 B15936.145;46867 B15936.154;46929 B15936.137;47017 B15936.121"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13853 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1537479) 67108864, degreeTerms% "13853 1;1\
    3859 -1;23081 -1;24020 -1;29418 -1;34200 -1;29433 -1;34213 -1;35965 -1;40205 -1;31557 -1;3\
    4474 -1;39610 -1;40697 -1;39634 -1;40716 -1;44476 -1;44683 -1;38411 -1;44980 -1;41266 -1;4\
    5462 -1;41323 -1;45478 -1;42401 -1;46263 -1;45652 -1;45909 -1;46468 -1;46683 -1;46479 -1;4\
    6697 -1;46867 -1;47018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13859 B15936.89;23081 B15936.90;24020 B15936.91;29418 B15936.92;34200 B15936.93;29433 B15936.9\
    4;34213 B15936.95;35965 B15936.96;40205 B15936.97;31557 B15936.98;34474 B15936.99;39610 B15936\
    .100;40697 B15936.101;39634 B15936.102;40716 B15936.103;44476 B15936.104;44683 B15936.105;3841\
    1 B15936.106;44980 B15936.107;41266 B15936.108;45462 B15936.109;41323 B15936.110;45478 B15936.\
    111;42401 B15936.112;46263 B15936.113;45652 B15936.114;45909 B15936.115;46468 B15936.116;4668\
    3 B15936.117;46479 B15936.118;46697 B15936.119;46867 B15936.120;47018 B15936.121"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13853 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-720349) 33554432, degreeTerms% "13853 1;13\
    858 -1;23332 -1;24020 -1;31773 -1;34200 -1;31788 -1;34213 -1;39828 -1;40205 -1;31902 -1;34\
    474 -1;40008 -1;40697 -1;40022 -1;40716 -1;44602 -1;44683 -1;43935 -1;44980 -1;45173 -1;45\
    462 -1;45229 -1;45478 -1;45737 -1;46263 -1;45785 -1;45909 -1;46604 -1;46683 -1;46617 -1;46\
    697 -1;46930 -1;47018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13858 B15936.89;23332 B15936.122;24020 B15936.91;31773 B15936.123;34200 B15936.93;31788 B\
      15936.124;34213 B15936.95;39828 B15936.125;40205 B15936.97;31902 B15936.126;34474 B15936\
      .99;40008 B15936.127;40697 B15936.101;40022 B15936.128;40716 B15936.103;44602 B15936.129\
      \x3b44683 B15936.105;43935 B15936.130;44980 B15936.107;45173 B15936.131;45462 B15936.109\
      \x3b45229 B15936.132;45478 B15936.111;45737 B15936.133;46263 B15936.113;45785 B15936.134\
      \x3b45909 B15936.115;46604 B15936.135;46683 B15936.117;46617 B15936.136;46697 B15936.119\
      \x3b46930 B15936.137;47018 B15936.121"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13853 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1139809) 33554432, degreeTerms% "13853 1;1\
    3857 -1;26218 -1;29418 -1;31773 -1;34200 -1;29951 -1;35965 -1;39828 -1;40205 -1;37140 -1;3\
    9610 -1;40008 -1;40697 -1;41513 -1;44476 -1;44602 -1;44683 -1;33676 -1;41266 -1;45173 -1;4\
    5462 -1;36425 -1;42401 -1;45737 -1;46263 -1;42237 -1;46468 -1;46604 -1;46683 -1;43105 -1;4\
    6867 -1;46930 -1;47018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13857 B15936.89;26218 B15936.138;29418 B15936.92;31773 B15936.123;34200 B15936.93;29951 B\
      15936.139;35965 B15936.96;39828 B15936.125;40205 B15936.97;37140 B15936.140;39610 B15936\
      .100;40008 B15936.127;40697 B15936.101;41513 B15936.141;44476 B15936.104;44602 B15936.12\
      9;44683 B15936.105;33676 B15936.142;41266 B15936.108;45173 B15936.131;45462 B15936.109;3\
      6425 B15936.143;42401 B15936.112;45737 B15936.133;46263 B15936.113;42237 B15936.158;4646\
      8 B15936.116;46604 B15936.135;46683 B15936.117;43105 B15936.145;46867 B15936.120;46930 B\
      15936.137;47018 B15936.121"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13853 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1839051) 67108864, degreeTerms% "13853 1;1\
    3856 -1;26264 -1;29433 -1;31788 -1;34213 -1;29951 -1;35965 -1;39828 -1;40205 -1;37197 -1;3\
    9634 -1;40022 -1;40716 -1;41513 -1;44476 -1;44602 -1;44683 -1;33732 -1;41323 -1;45229 -1;4\
    5478 -1;36425 -1;42401 -1;45737 -1;46263 -1;42269 -1;46479 -1;46617 -1;46697 -1;43105 -1;4\
    6867 -1;46930 -1;47018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13856 B15936.89;26264 B15936.146;29433 B15936.94;31788 B15936.124;34213 B15936.95;29951 B\
      15936.139;35965 B15936.96;39828 B15936.125;40205 B15936.97;37197 B15936.147;39634 B15936\
      .102;40022 B15936.128;40716 B15936.103;41513 B15936.141;44476 B15936.104;44602 B15936.12\
      9;44683 B15936.105;33732 B15936.148;41323 B15936.110;45229 B15936.132;45478 B15936.111;3\
      6425 B15936.143;42401 B15936.112;45737 B15936.133;46263 B15936.113;42269 B15936.149;4647\
      9 B15936.118;46617 B15936.136;46697 B15936.119;43105 B15936.145;46867 B15936.120;46930 B\
      15936.137;47018 B15936.121"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13853 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-971229) 33554432, degreeTerms% "13853 1;13\
    855 -1;30351 -1;31557 -1;31902 -1;34474 -1;37140 -1;39610 -1;40008 -1;40697 -1;37197 -1;39\
    634 -1;40022 -1;40716 -1;41513 -1;44476 -1;44602 -1;44683 -1;39938 -1;45652 -1;45785 -1;45\
    909 -1;42237 -1;46468 -1;46604 -1;46683 -1;42269 -1;46479 -1;46617 -1;46697 -1;43105 -1;46\
    867 -1;46930 -1;47018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13855 B15936.89;30351 B15936.150;31557 B15936.98;31902 B15936.126;34474 B15936.99;37140 B15936\
    .140;39610 B15936.100;40008 B15936.127;40697 B15936.101;37197 B15936.147;39634 B15936.102;4002\
    2 B15936.128;40716 B15936.103;41513 B15936.141;44476 B15936.104;44602 B15936.129;44683 B15936.\
    105;39938 B15936.151;45652 B15936.114;45785 B15936.134;45909 B15936.115;42237 B15936.158;4646\
    8 B15936.116;46604 B15936.135;46683 B15936.117;42269 B15936.149;46479 B15936.118;46617 B15936.\
    136;46697 B15936.119;43105 B15936.145;46867 B15936.120;46930 B15936.137;47018 B15936.121"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13853 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1239111) 33554432, degreeTerms% "13853 1;1\
    3854 -1;31003 -1;38411 -1;43935 -1;44980 -1;33676 -1;41266 -1;45173 -1;45462 -1;33732 -1;4\
    1323 -1;45229 -1;45478 -1;36425 -1;42401 -1;45737 -1;46263 -1;39938 -1;45652 -1;45785 -1;4\
    5909 -1;42237 -1;46468 -1;46604 -1;46683 -1;42269 -1;46479 -1;46617 -1;46697 -1;43105 -1;4\
    6867 -1;46930 -1;47018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13854 B15936.89;31003 B15936.152;38411 B15936.106;43935 B15936.130;44980 B15936.107;33676 B159\
    36.142;41266 B15936.108;45173 B15936.131;45462 B15936.109;33732 B15936.148;41323 B15936.110;45\
    229 B15936.132;45478 B15936.111;36425 B15936.143;42401 B15936.112;45737 B15936.133;46263 B1593\
    6.113;39938 B15936.151;45652 B15936.114;45785 B15936.134;45909 B15936.115;42237 B15936.158;464\
    68 B15936.116;46604 B15936.135;46683 B15936.117;42269 B15936.149;46479 B15936.118;46617 B15936\
    .136;46697 B15936.119;43105 B15936.145;46867 B15936.120;46930 B15936.137;47018 B15936.121"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16096


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13860 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-541671) 67108864, degreeTerms% "13860 1;13866 -\
    1;23082 -1;24021 -1;29422 -1;34201 -1;29429 -1;34212 -1;35967 -1;40206 -1;31558 -1;34475 -1;39\
    611 -1;40698 -1;39633 -1;40715 -1;44477 -1;44684 -1;38413 -1;44981 -1;41273 -1;45465 -1;41292 \
    -1;45475 -1;42405 -1;46266 -1;45653 -1;45910 -1;46470 -1;46684 -1;46478 -1;46696 -1;46870 -1;4\
    7019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13866 B15936.89;23082 B15936.90;24021 B15936.91;29422 B15936.92;34201 B15936.93;29429 B15936.9\
    4;34212 B15936.95;35967 B15936.96;40206 B15936.97;31558 B15936.98;34475 B15936.99;39611 B15936\
    .100;40698 B15936.101;39633 B15936.102;40715 B15936.103;44477 B15936.104;44684 B15936.105;3841\
    3 B15936.106;44981 B15936.107;41273 B15936.108;45465 B15936.109;41292 B15936.110;45475 B15936.\
    111;42405 B15936.112;46266 B15936.113;45653 B15936.114;45910 B15936.115;46470 B15936.116;4668\
    4 B15936.117;46478 B15936.118;46696 B15936.119;46870 B15936.120;47019 B15936.121"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13860 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-861079) 67108864, degreeTerms% "13860 1;13865 -\
    1;23333 -1;24021 -1;31784 -1;34201 -1;31777 -1;34212 -1;39829 -1;40206 -1;31903 -1;34475 -1;40\
    020 -1;40698 -1;40010 -1;40715 -1;44603 -1;44684 -1;43936 -1;44981 -1;45179 -1;45465 -1;45199 \
    -1;45475 -1;45740 -1;46266 -1;45786 -1;45910 -1;46605 -1;46684 -1;46616 -1;46696 -1;46931 -1;4\
    7019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13865 B15936.89;23333 B15936.159;24021 B15936.91;31784 B15936.123;34201 B15936.93;31777 B\
      15936.124;34212 B15936.95;39829 B15936.125;40206 B15936.97;31903 B15936.160;34475 B15936\
      .99;40020 B15936.127;40698 B15936.101;40010 B15936.128;40715 B15936.103;44603 B15936.129\
      \x3b44684 B15936.105;43936 B15936.161;44981 B15936.107;45179 B15936.131;45465 B15936.109\
      \x3b45199 B15936.132;45475 B15936.111;45740 B15936.133;46266 B15936.113;45786 B15936.134\
      \x3b45910 B15936.115;46605 B15936.135;46684 B15936.117;46616 B15936.136;46696 B15936.119\
      \x3b46931 B15936.137;47019 B15936.121"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13860 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-20319) 4194304, degreeTerms% "13860 1;1386\
    4 -1;26224 -1;29422 -1;31784 -1;34201 -1;29955 -1;35967 -1;39829 -1;40206 -1;37148 -1;3961\
    1 -1;40020 -1;40698 -1;41516 -1;44477 -1;44603 -1;44684 -1;33683 -1;41273 -1;45179 -1;4546\
    5 -1;36428 -1;42405 -1;45740 -1;46266 -1;42242 -1;46470 -1;46605 -1;46684 -1;43108 -1;4687\
    0 -1;46931 -1;47019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13864 B15936.89;26224 B15936.138;29422 B15936.92;31784 B15936.123;34201 B15936.93;29955 B\
      15936.139;35967 B15936.96;39829 B15936.125;40206 B15936.97;37148 B15936.140;39611 B15936\
      .100;40020 B15936.127;40698 B15936.101;41516 B15936.141;44477 B15936.104;44603 B15936.12\
      9;44684 B15936.105;33683 B15936.142;41273 B15936.108;45179 B15936.131;45465 B15936.109;3\
      6428 B15936.143;42405 B15936.112;45740 B15936.133;46266 B15936.113;42242 B15936.144;4647\
      0 B15936.116;46605 B15936.135;46684 B15936.117;43108 B15936.145;46870 B15936.120;46931 B\
      15936.137;47019 B15936.121"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13860 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-235681) 16777216, degreeTerms% "13860 1;13863 -\
    1;26240 -1;29429 -1;31777 -1;34212 -1;29955 -1;35967 -1;39829 -1;40206 -1;37156 -1;39633 -1;40\
    010 -1;40715 -1;41516 -1;44477 -1;44603 -1;44684 -1;33700 -1;41292 -1;45199 -1;45475 -1;36428 \
    -1;42405 -1;45740 -1;46266 -1;42251 -1;46478 -1;46616 -1;46696 -1;43108 -1;46870 -1;46931 -1;4\
    7019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13863 B15936.89;26240 B15936.146;29429 B15936.94;31777 B15936.124;34212 B15936.95;29955 B\
      15936.139;35967 B15936.96;39829 B15936.125;40206 B15936.97;37156 B15936.147;39633 B15936\
      .102;40010 B15936.128;40715 B15936.103;41516 B15936.141;44477 B15936.104;44603 B15936.12\
      9;44684 B15936.105;33700 B15936.148;41292 B15936.110;45199 B15936.132;45475 B15936.111;3\
      6428 B15936.143;42405 B15936.112;45740 B15936.133;46266 B15936.113;42251 B15936.162;4647\
      8 B15936.118;46616 B15936.136;46696 B15936.119;43108 B15936.145;46870 B15936.120;46931 B\
      15936.137;47019 B15936.121"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13860 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-240373) 33554432, degreeTerms% "13860 1;13862 -\
    1;30352 -1;31558 -1;31903 -1;34475 -1;37148 -1;39611 -1;40020 -1;40698 -1;37156 -1;39633 -1;40\
    010 -1;40715 -1;41516 -1;44477 -1;44603 -1;44684 -1;39940 -1;45653 -1;45786 -1;45910 -1;42242 \
    -1;46470 -1;46605 -1;46684 -1;42251 -1;46478 -1;46616 -1;46696 -1;43108 -1;46870 -1;46931 -1;4\
    7019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13862 B15936.89;30352 B15936.150;31558 B15936.98;31903 B15936.160;34475 B15936.99;37148 B15936\
    .140;39611 B15936.100;40020 B15936.127;40698 B15936.101;37156 B15936.147;39633 B15936.102;4001\
    0 B15936.128;40715 B15936.103;41516 B15936.141;44477 B15936.104;44603 B15936.129;44684 B15936.\
    105;39940 B15936.151;45653 B15936.114;45786 B15936.134;45910 B15936.115;42242 B15936.144;4647\
    0 B15936.116;46605 B15936.135;46684 B15936.117;42251 B15936.162;46478 B15936.118;46616 B15936.\
    136;46696 B15936.119;43108 B15936.145;46870 B15936.120;46931 B15936.137;47019 B15936.121"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13860 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-25353) 16777216, degreeTerms% "13860 1;1386\
    1 -1;31006 -1;38413 -1;43936 -1;44981 -1;33683 -1;41273 -1;45179 -1;45465 -1;33700 -1;4129\
    2 -1;45199 -1;45475 -1;36428 -1;42405 -1;45740 -1;46266 -1;39940 -1;45653 -1;45786 -1;4591\
    0 -1;42242 -1;46470 -1;46605 -1;46684 -1;42251 -1;46478 -1;46616 -1;46696 -1;43108 -1;4687\
    0 -1;46931 -1;47019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13861 B15936.89;31006 B15936.152;38413 B15936.106;43936 B15936.161;44981 B15936.107;33683 B159\
    36.142;41273 B15936.108;45179 B15936.131;45465 B15936.109;33700 B15936.148;41292 B15936.110;45\
    199 B15936.132;45475 B15936.111;36428 B15936.143;42405 B15936.112;45740 B15936.133;46266 B1593\
    6.113;39940 B15936.151;45653 B15936.114;45786 B15936.134;45910 B15936.115;42242 B15936.144;464\
    70 B15936.116;46605 B15936.135;46684 B15936.117;42251 B15936.162;46478 B15936.118;46616 B15936\
    .136;46696 B15936.119;43108 B15936.145;46870 B15936.120;46931 B15936.137;47019 B15936.121"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13867 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-20263) 16777216, degreeTerms% "13867 1;1387\
    3 -1;23083 -1;24022 -1;29423 -1;34203 -1;29434 -1;34215 -1;35969 -1;40208 -1;31559 -1;3447\
    7 -1;39612 -1;40699 -1;39635 -1;40718 -1;44478 -1;44685 -1;38408 -1;44979 -1;41275 -1;4546\
    8 -1;41325 -1;45481 -1;42411 -1;46270 -1;45650 -1;45911 -1;46471 -1;46685 -1;46480 -1;4669\
    8 -1;46871 -1;47020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13873 B15936.89;23083 B15936.90;24022 B15936.91;29423 B15936.92;34203 B15936.93;29434 B15936.9\
    4;34215 B15936.95;35969 B15936.96;40208 B15936.97;31559 B15936.98;34477 B15936.99;39612 B15936\
    .100;40699 B15936.101;39635 B15936.102;40718 B15936.103;44478 B15936.104;44685 B15936.105;3840\
    8 B15936.106;44979 B15936.107;41275 B15936.108;45468 B15936.109;41325 B15936.110;45481 B15936.\
    111;42411 B15936.112;46270 B15936.113;45650 B15936.114;45911 B15936.115;46471 B15936.116;4668\
    5 B15936.117;46480 B15936.118;46698 B15936.119;46871 B15936.120;47020 B15936.121"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13867 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-81245) 67108864, degreeTerms% "13867 1;1387\
    2 -1;23341 -1;24022 -1;31794 -1;34203 -1;31798 -1;34215 -1;39831 -1;40208 -1;31911 -1;3447\
    7 -1;40041 -1;40699 -1;40043 -1;40718 -1;44605 -1;44685 -1;43926 -1;44979 -1;45181 -1;4546\
    8 -1;45231 -1;45481 -1;45744 -1;46270 -1;45787 -1;45911 -1;46606 -1;46685 -1;46618 -1;4669\
    8 -1;46932 -1;47020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13872 B15936.89;23341 B15936.122;24022 B15936.91;31794 B15936.123;34203 B15936.93;31798 B\
      15936.124;34215 B15936.95;39831 B15936.125;40208 B15936.97;31911 B15936.163;34477 B15936\
      .99;40041 B15936.127;40699 B15936.101;40043 B15936.128;40718 B15936.103;44605 B15936.129\
      \x3b44685 B15936.105;43926 B15936.130;44979 B15936.107;45181 B15936.131;45468 B15936.109\
      \x3b45231 B15936.132;45481 B15936.111;45744 B15936.133;46270 B15936.113;45787 B15936.134\
      \x3b45911 B15936.115;46606 B15936.135;46685 B15936.117;46618 B15936.136;46698 B15936.119\
      \x3b46932 B15936.137;47020 B15936.121"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13867 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (112141) 67108864, degreeTerms% "13867 1;1387\
    1 -1;26226 -1;29423 -1;31794 -1;34203 -1;29960 -1;35969 -1;39831 -1;40208 -1;37149 -1;3961\
    2 -1;40041 -1;40699 -1;41521 -1;44478 -1;44605 -1;44685 -1;33679 -1;41275 -1;45181 -1;4546\
    8 -1;36430 -1;42411 -1;45744 -1;46270 -1;42239 -1;46471 -1;46606 -1;46685 -1;43111 -1;4687\
    1 -1;46932 -1;47020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13871 B15936.89;26226 B15936.138;29423 B15936.92;31794 B15936.123;34203 B15936.93;29960 B\
      15936.139;35969 B15936.96;39831 B15936.125;40208 B15936.97;37149 B15936.140;39612 B15936\
      .100;40041 B15936.127;40699 B15936.101;41521 B15936.141;44478 B15936.104;44605 B15936.12\
      9;44685 B15936.105;33679 B15936.142;41275 B15936.108;45181 B15936.131;45468 B15936.109;3\
      6430 B15936.143;42411 B15936.112;45744 B15936.133;46270 B15936.113;42239 B15936.158;4647\
      1 B15936.116;46606 B15936.135;46685 B15936.117;43111 B15936.145;46871 B15936.120;46932 B\
      15936.137;47020 B15936.121"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13867 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-123139) 16777216, degreeTerms% "13867 1;13870 -\
    1;26266 -1;29434 -1;31798 -1;34215 -1;29960 -1;35969 -1;39831 -1;40208 -1;37198 -1;39635 -1;40\
    043 -1;40718 -1;41521 -1;44478 -1;44605 -1;44685 -1;33721 -1;41325 -1;45231 -1;45481 -1;36430 \
    -1;42411 -1;45744 -1;46270 -1;42263 -1;46480 -1;46618 -1;46698 -1;43111 -1;46871 -1;46932 -1;4\
    7020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13870 B15936.89;26266 B15936.146;29434 B15936.94;31798 B15936.124;34215 B15936.95;29960 B\
      15936.139;35969 B15936.96;39831 B15936.125;40208 B15936.97;37198 B15936.147;39635 B15936\
      .102;40043 B15936.128;40718 B15936.103;41521 B15936.141;44478 B15936.104;44605 B15936.12\
      9;44685 B15936.105;33721 B15936.148;41325 B15936.110;45231 B15936.132;45481 B15936.111;3\
      6430 B15936.143;42411 B15936.112;45744 B15936.133;46270 B15936.113;42263 B15936.162;4648\
      0 B15936.118;46618 B15936.136;46698 B15936.119;43111 B15936.145;46871 B15936.120;46932 B\
      15936.137;47020 B15936.121"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13867 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (60089) 67108864, degreeTerms% "13867 1;1386\
    9 -1;30353 -1;31559 -1;31911 -1;34477 -1;37149 -1;39612 -1;40041 -1;40699 -1;37198 -1;3963\
    5 -1;40043 -1;40718 -1;41521 -1;44478 -1;44605 -1;44685 -1;39907 -1;45650 -1;45787 -1;4591\
    1 -1;42239 -1;46471 -1;46606 -1;46685 -1;42263 -1;46480 -1;46618 -1;46698 -1;43111 -1;4687\
    1 -1;46932 -1;47020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13869 B15936.89;30353 B15936.150;31559 B15936.98;31911 B15936.163;34477 B15936.99;37149 B15936\
    .140;39612 B15936.100;40041 B15936.127;40699 B15936.101;37198 B15936.147;39635 B15936.102;4004\
    3 B15936.128;40718 B15936.103;41521 B15936.141;44478 B15936.104;44605 B15936.129;44685 B15936.\
    105;39907 B15936.151;45650 B15936.114;45787 B15936.134;45911 B15936.115;42239 B15936.158;4647\
    1 B15936.116;46606 B15936.135;46685 B15936.117;42263 B15936.162;46480 B15936.118;46618 B15936.\
    136;46698 B15936.119;43111 B15936.145;46871 B15936.120;46932 B15936.137;47020 B15936.121"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13867 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-338371) 33554432, degreeTerms% "13867 1;13\
    868 -1;30986 -1;38408 -1;43926 -1;44979 -1;33679 -1;41275 -1;45181 -1;45468 -1;33721 -1;41\
    325 -1;45231 -1;45481 -1;36430 -1;42411 -1;45744 -1;46270 -1;39907 -1;45650 -1;45787 -1;45\
    911 -1;42239 -1;46471 -1;46606 -1;46685 -1;42263 -1;46480 -1;46618 -1;46698 -1;43111 -1;46\
    871 -1;46932 -1;47020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13868 B15936.89;30986 B15936.152;38408 B15936.106;43926 B15936.130;44979 B15936.107;33679 B159\
    36.142;41275 B15936.108;45181 B15936.131;45468 B15936.109;33721 B15936.148;41325 B15936.110;45\
    231 B15936.132;45481 B15936.111;36430 B15936.143;42411 B15936.112;45744 B15936.133;46270 B1593\
    6.113;39907 B15936.151;45650 B15936.114;45787 B15936.134;45911 B15936.115;42239 B15936.158;464\
    71 B15936.116;46606 B15936.135;46685 B15936.117;42263 B15936.162;46480 B15936.118;46618 B15936\
    .136;46698 B15936.119;43111 B15936.145;46871 B15936.120;46932 B15936.137;47020 B15936.121"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13874 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-14199) 4194304, degreeTerms% "13874 1;1388\
    0 -1;23084 -1;24023 -1;29419 -1;34204 -1;29430 -1;34216 -1;35964 -1;40209 -1;31560 -1;3448\
    1 -1;39614 -1;40701 -1;39637 -1;40720 -1;44479 -1;44686 -1;38410 -1;44983 -1;41265 -1;4546\
    1 -1;41281 -1;45474 -1;42390 -1;46261 -1;45654 -1;45916 -1;46452 -1;46686 -1;46456 -1;4669\
    9 -1;46857 -1;47021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13880 B15936.89;23084 B15936.90;24023 B15936.91;29419 B15936.92;34204 B15936.93;29430 B15936.9\
    4;34216 B15936.95;35964 B15936.96;40209 B15936.97;31560 B15936.98;34481 B15936.99;39614 B15936\
    .100;40701 B15936.101;39637 B15936.102;40720 B15936.103;44479 B15936.104;44686 B15936.105;3841\
    0 B15936.106;44983 B15936.107;41265 B15936.108;45461 B15936.109;41281 B15936.110;45474 B15936.\
    111;42390 B15936.112;46261 B15936.113;45654 B15936.114;45916 B15936.115;46452 B15936.116;4668\
    6 B15936.117;46456 B15936.164;46699 B15936.119;46857 B15936.120;47021 B15936.121"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13874 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-390049) 67108864, degreeTerms% "13874 1;13\
    879 -1;23356 -1;24023 -1;31812 -1;34204 -1;31822 -1;34216 -1;39832 -1;40209 -1;31924 -1;34\
    481 -1;40055 -1;40701 -1;40070 -1;40720 -1;44606 -1;44686 -1;43962 -1;44983 -1;45172 -1;45\
    461 -1;45188 -1;45474 -1;45729 -1;46261 -1;45792 -1;45916 -1;46607 -1;46686 -1;46619 -1;46\
    699 -1;46933 -1;47021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13879 B15936.89;23356 B15936.122;24023 B15936.91;31812 B15936.123;34204 B15936.93;31822 B\
      15936.124;34216 B15936.95;39832 B15936.125;40209 B15936.97;31924 B15936.126;34481 B15936\
      .99;40055 B15936.127;40701 B15936.101;40070 B15936.128;40720 B15936.103;44606 B15936.129\
      \x3b44686 B15936.105;43962 B15936.130;44983 B15936.107;45172 B15936.131;45461 B15936.109\
      \x3b45188 B15936.132;45474 B15936.111;45729 B15936.133;46261 B15936.113;45792 B15936.134\
      \x3b45916 B15936.115;46607 B15936.155;46686 B15936.117;46619 B15936.136;46699 B15936.119\
      \x3b46933 B15936.137;47021 B15936.121"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13874 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-38265) 16777216, degreeTerms% "13874 1;13878 -\
    1;26217 -1;29419 -1;31812 -1;34204 -1;29943 -1;35964 -1;39832 -1;40209 -1;37141 -1;39614 -1;40\
    055 -1;40701 -1;41493 -1;44479 -1;44606 -1;44686 -1;33663 -1;41265 -1;45172 -1;45461 -1;36417 \
    -1;42390 -1;45729 -1;46261 -1;42225 -1;46452 -1;46607 -1;46686 -1;43089 -1;46857 -1;46933 -1;4\
    7021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13878 B15936.89;26217 B15936.138;29419 B15936.92;31812 B15936.123;34204 B15936.93;29943 B\
      15936.139;35964 B15936.96;39832 B15936.125;40209 B15936.97;37141 B15936.140;39614 B15936\
      .100;40055 B15936.127;40701 B15936.101;41493 B15936.141;44479 B15936.104;44606 B15936.12\
      9;44686 B15936.105;33663 B15936.142;41265 B15936.108;45172 B15936.131;45461 B15936.109;3\
      6417 B15936.143;42390 B15936.112;45729 B15936.133;46261 B15936.113;42225 B15936.144;4645\
      2 B15936.116;46607 B15936.155;46686 B15936.117;43089 B15936.145;46857 B15936.120;46933 B\
      15936.137;47021 B15936.121"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13874 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-171725) 33554432, degreeTerms% "13874 1;13\
    877 -1;26231 -1;29430 -1;31822 -1;34216 -1;29943 -1;35964 -1;39832 -1;40209 -1;37165 -1;39\
    637 -1;40070 -1;40720 -1;41493 -1;44479 -1;44606 -1;44686 -1;33670 -1;41281 -1;45188 -1;45\
    474 -1;36417 -1;42390 -1;45729 -1;46261 -1;42232 -1;46456 -1;46619 -1;46699 -1;43089 -1;46\
    857 -1;46933 -1;47021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13877 B15936.89;26231 B15936.146;29430 B15936.94;31822 B15936.124;34216 B15936.95;29943 B\
      15936.139;35964 B15936.96;39832 B15936.125;40209 B15936.97;37165 B15936.147;39637 B15936\
      .102;40070 B15936.128;40720 B15936.103;41493 B15936.141;44479 B15936.104;44606 B15936.12\
      9;44686 B15936.105;33670 B15936.148;41281 B15936.110;45188 B15936.132;45474 B15936.111;3\
      6417 B15936.143;42390 B15936.112;45729 B15936.133;46261 B15936.113;42232 B15936.149;4645\
      6 B15936.164;46619 B15936.136;46699 B15936.119;43089 B15936.145;46857 B15936.120;46933 B\
      15936.137;47021 B15936.121"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16112


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13874 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-145393) 67108864, degreeTerms% "13874 1;13876 -\
    1;30354 -1;31560 -1;31924 -1;34481 -1;37141 -1;39614 -1;40055 -1;40701 -1;37165 -1;39637 -1;40\
    070 -1;40720 -1;41493 -1;44479 -1;44606 -1;44686 -1;39935 -1;45654 -1;45792 -1;45916 -1;42225 \
    -1;46452 -1;46607 -1;46686 -1;42232 -1;46456 -1;46619 -1;46699 -1;43089 -1;46857 -1;46933 -1;4\
    7021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13876 B15936.89;30354 B15936.150;31560 B15936.98;31924 B15936.126;34481 B15936.99;37141 B15936\
    .140;39614 B15936.100;40055 B15936.127;40701 B15936.101;37165 B15936.147;39637 B15936.102;4007\
    0 B15936.128;40720 B15936.103;41493 B15936.141;44479 B15936.104;44606 B15936.129;44686 B15936.\
    105;39935 B15936.151;45654 B15936.114;45792 B15936.134;45916 B15936.115;42225 B15936.144;4645\
    2 B15936.116;46607 B15936.155;46686 B15936.117;42232 B15936.149;46456 B15936.164;46619 B15936.\
    136;46699 B15936.119;43089 B15936.145;46857 B15936.120;46933 B15936.137;47021 B15936.121"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13874 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-554627) 67108864, degreeTerms% "13874 1;13875 -\
    1;30997 -1;38410 -1;43962 -1;44983 -1;33663 -1;41265 -1;45172 -1;45461 -1;33670 -1;41281 -1;45\
    188 -1;45474 -1;36417 -1;42390 -1;45729 -1;46261 -1;39935 -1;45654 -1;45792 -1;45916 -1;42225 \
    -1;46452 -1;46607 -1;46686 -1;42232 -1;46456 -1;46619 -1;46699 -1;43089 -1;46857 -1;46933 -1;4\
    7021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13875 B15936.89;30997 B15936.152;38410 B15936.106;43962 B15936.130;44983 B15936.107;33663 B159\
    36.142;41265 B15936.108;45172 B15936.131;45461 B15936.109;33670 B15936.148;41281 B15936.110;45\
    188 B15936.132;45474 B15936.111;36417 B15936.143;42390 B15936.112;45729 B15936.133;46261 B1593\
    6.113;39935 B15936.151;45654 B15936.114;45792 B15936.134;45916 B15936.115;42225 B15936.144;464\
    52 B15936.116;46607 B15936.155;46686 B15936.117;42232 B15936.149;46456 B15936.164;46619 B15936\
    .136;46699 B15936.119;43089 B15936.145;46857 B15936.120;46933 B15936.137;47021 B15936.121"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13881 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-545271) 33554432, degreeTerms% "13881 1;13887 -\
    1;23085 -1;24024 -1;29420 -1;34205 -1;29435 -1;34219 -1;35966 -1;40211 -1;31554 -1;34478 -1;39\
    613 -1;40700 -1;39639 -1;40722 -1;44480 -1;44687 -1;38412 -1;44984 -1;41268 -1;45464 -1;41324 \
    -1;45479 -1;42402 -1;46264 -1;45647 -1;45914 -1;46467 -1;46687 -1;46482 -1;46701 -1;46866 -1;4\
    7022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13887 B15936.89;23085 B15936.90;24024 B15936.91;29420 B15936.92;34205 B15936.93;29435 B15936.9\
    4;34219 B15936.95;35966 B15936.96;40211 B15936.97;31554 B15936.98;34478 B15936.99;39613 B15936\
    .100;40700 B15936.101;39639 B15936.102;40722 B15936.103;44480 B15936.104;44687 B15936.105;3841\
    2 B15936.106;44984 B15936.107;41268 B15936.108;45464 B15936.109;41324 B15936.110;45479 B15936.\
    111;42402 B15936.112;46264 B15936.113;45647 B15936.114;45914 B15936.115;46467 B15936.116;4668\
    7 B15936.117;46482 B15936.118;46701 B15936.119;46866 B15936.120;47022 B15936.121"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13881 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-926997) 67108864, degreeTerms% "13881 1;13886 -\
    1;23357 -1;24024 -1;31813 -1;34205 -1;31840 -1;34219 -1;39834 -1;40211 -1;31921 -1;34478 -1;40\
    054 -1;40700 -1;40072 -1;40722 -1;44608 -1;44687 -1;43963 -1;44984 -1;45175 -1;45464 -1;45230 \
    -1;45479 -1;45738 -1;46264 -1;45790 -1;45914 -1;46607 -1;46687 -1;46621 -1;46701 -1;46934 -1;4\
    7022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13886 B15936.89;23357 B15936.122;24024 B15936.91;31813 B15936.123;34205 B15936.93;31840 B\
      15936.124;34219 B15936.95;39834 B15936.125;40211 B15936.97;31921 B15936.126;34478 B15936\
      .99;40054 B15936.127;40700 B15936.101;40072 B15936.128;40722 B15936.103;44608 B15936.129\
      \x3b44687 B15936.105;43963 B15936.130;44984 B15936.107;45175 B15936.131;45464 B15936.109\
      \x3b45230 B15936.132;45479 B15936.111;45738 B15936.133;46264 B15936.113;45790 B15936.165\
      \x3b45914 B15936.115;46607 B15936.135;46687 B15936.117;46621 B15936.136;46701 B15936.119\
      \x3b46934 B15936.137;47022 B15936.121"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13881 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-365021) 33554432, degreeTerms% "13881 1;13885 -\
    1;26219 -1;29420 -1;31813 -1;34205 -1;29952 -1;35966 -1;39834 -1;40211 -1;37128 -1;39613 -1;40\
    054 -1;40700 -1;41501 -1;44480 -1;44608 -1;44687 -1;33675 -1;41268 -1;45175 -1;45464 -1;36424 \
    -1;42402 -1;45738 -1;46264 -1;42225 -1;46467 -1;46607 -1;46687 -1;43095 -1;46866 -1;46934 -1;4\
    7022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13885 B15936.89;26219 B15936.138;29420 B15936.92;31813 B15936.123;34205 B15936.93;29952 B\
      15936.139;35966 B15936.96;39834 B15936.125;40211 B15936.97;37128 B15936.140;39613 B15936\
      .100;40054 B15936.127;40700 B15936.101;41501 B15936.141;44480 B15936.104;44608 B15936.12\
      9;44687 B15936.105;33675 B15936.142;41268 B15936.108;45175 B15936.131;45464 B15936.109;3\
      6424 B15936.143;42402 B15936.112;45738 B15936.133;46264 B15936.113;42225 B15936.158;4646\
      7 B15936.116;46607 B15936.135;46687 B15936.117;43095 B15936.145;46866 B15936.120;46934 B\
      15936.137;47022 B15936.121"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13881 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-194497) 16777216, degreeTerms% "13881 1;13884 -\
    1;26265 -1;29435 -1;31840 -1;34219 -1;29952 -1;35966 -1;39834 -1;40211 -1;37186 -1;39639 -1;40\
    072 -1;40722 -1;41501 -1;44480 -1;44608 -1;44687 -1;33731 -1;41324 -1;45230 -1;45479 -1;36424 \
    -1;42402 -1;45738 -1;46264 -1;42266 -1;46482 -1;46621 -1;46701 -1;43095 -1;46866 -1;46934 -1;4\
    7022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13884 B15936.89;26265 B15936.146;29435 B15936.94;31840 B15936.124;34219 B15936.95;29952 B\
      15936.139;35966 B15936.96;39834 B15936.125;40211 B15936.97;37186 B15936.147;39639 B15936\
      .102;40072 B15936.128;40722 B15936.103;41501 B15936.141;44480 B15936.104;44608 B15936.12\
      9;44687 B15936.105;33731 B15936.148;41324 B15936.110;45230 B15936.132;45479 B15936.111;3\
      6424 B15936.143;42402 B15936.112;45738 B15936.133;46264 B15936.113;42266 B15936.149;4648\
      2 B15936.118;46621 B15936.136;46701 B15936.119;43095 B15936.145;46866 B15936.120;46934 B\
      15936.137;47022 B15936.121"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13881 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-752245) 33554432, degreeTerms% "13881 1;13883 -\
    1;30335 -1;31554 -1;31921 -1;34478 -1;37128 -1;39613 -1;40054 -1;40700 -1;37186 -1;39639 -1;40\
    072 -1;40722 -1;41501 -1;44480 -1;44608 -1;44687 -1;39921 -1;45647 -1;45790 -1;45914 -1;42225 \
    -1;46467 -1;46607 -1;46687 -1;42266 -1;46482 -1;46621 -1;46701 -1;43095 -1;46866 -1;46934 -1;4\
    7022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13883 B15936.89;30335 B15936.150;31554 B15936.98;31921 B15936.126;34478 B15936.99;37128 B15936\
    .140;39613 B15936.100;40054 B15936.127;40700 B15936.101;37186 B15936.147;39639 B15936.102;4007\
    2 B15936.128;40722 B15936.103;41501 B15936.141;44480 B15936.104;44608 B15936.129;44687 B15936.\
    105;39921 B15936.151;45647 B15936.114;45790 B15936.165;45914 B15936.115;42225 B15936.158;4646\
    7 B15936.116;46607 B15936.135;46687 B15936.117;42266 B15936.149;46482 B15936.118;46621 B15936.\
    136;46701 B15936.119;43095 B15936.145;46866 B15936.120;46934 B15936.137;47022 B15936.121"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13881 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-170025) 16777216, degreeTerms% "13881 1;13882 -\
    1;31002 -1;38412 -1;43963 -1;44984 -1;33675 -1;41268 -1;45175 -1;45464 -1;33731 -1;41324 -1;45\
    230 -1;45479 -1;36424 -1;42402 -1;45738 -1;46264 -1;39921 -1;45647 -1;45790 -1;45914 -1;42225 \
    -1;46467 -1;46607 -1;46687 -1;42266 -1;46482 -1;46621 -1;46701 -1;43095 -1;46866 -1;46934 -1;4\
    7022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13882 B15936.89;31002 B15936.152;38412 B15936.106;43963 B15936.130;44984 B15936.107;33675 B159\
    36.142;41268 B15936.108;45175 B15936.131;45464 B15936.109;33731 B15936.148;41324 B15936.110;45\
    230 B15936.132;45479 B15936.111;36424 B15936.143;42402 B15936.112;45738 B15936.133;46264 B1593\
    6.113;39921 B15936.151;45647 B15936.114;45790 B15936.165;45914 B15936.115;42225 B15936.158;464\
    67 B15936.116;46607 B15936.135;46687 B15936.117;42266 B15936.149;46482 B15936.118;46621 B15936\
    .136;46701 B15936.119;43095 B15936.145;46866 B15936.120;46934 B15936.137;47022 B15936.121"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13888 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1268825) 67108864, degreeTerms% "13888 1;13\
    894 -1;23086 -1;24025 -1;29424 -1;34207 -1;29431 -1;34217 -1;35968 -1;40213 -1;31555 -1;34\
    479 -1;39616 -1;40702 -1;39636 -1;40719 -1;44481 -1;44689 -1;38414 -1;44985 -1;41274 -1;45\
    466 -1;41311 -1;45477 -1;42406 -1;46267 -1;45648 -1;45915 -1;46469 -1;46688 -1;46481 -1;46\
    700 -1;46869 -1;47023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13894 B15936.89;23086 B15936.90;24025 B15936.91;29424 B15936.92;34207 B15936.93;29431 B15936.9\
    4;34217 B15936.95;35968 B15936.96;40213 B15936.97;31555 B15936.98;34479 B15936.99;39616 B15936\
    .100;40702 B15936.101;39636 B15936.102;40719 B15936.103;44481 B15936.104;44689 B15936.105;3841\
    4 B15936.106;44985 B15936.107;41274 B15936.108;45466 B15936.109;41311 B15936.110;45477 B15936.\
    111;42406 B15936.112;46267 B15936.113;45648 B15936.114;45915 B15936.115;46469 B15936.116;4668\
    8 B15936.117;46481 B15936.118;46700 B15936.119;46869 B15936.120;47023 B15936.121"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13888 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1549559) 67108864, degreeTerms% "13888 1;13\
    893 -1;23358 -1;24025 -1;31818 -1;34207 -1;31828 -1;34217 -1;39836 -1;40213 -1;31922 -1;34\
    479 -1;40057 -1;40702 -1;40069 -1;40719 -1;44610 -1;44689 -1;43964 -1;44985 -1;45180 -1;45\
    466 -1;45218 -1;45477 -1;45741 -1;46267 -1;45791 -1;45915 -1;46608 -1;46688 -1;46620 -1;46\
    700 -1;46935 -1;47023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13893 B15936.89;23358 B15936.122;24025 B15936.91;31818 B15936.123;34207 B15936.93;31828 B\
      15936.124;34217 B15936.95;39836 B15936.125;40213 B15936.97;31922 B15936.126;34479 B15936\
      .99;40057 B15936.127;40702 B15936.101;40069 B15936.128;40719 B15936.103;44610 B15936.129\
      \x3b44689 B15936.105;43964 B15936.130;44985 B15936.107;45180 B15936.131;45466 B15936.109\
      \x3b45218 B15936.132;45477 B15936.111;45741 B15936.133;46267 B15936.113;45791 B15936.166\
      \x3b45915 B15936.115;46608 B15936.135;46688 B15936.117;46620 B15936.136;46700 B15936.119\
      \x3b46935 B15936.137;47023 B15936.121"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13888 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-283983) 16777216, degreeTerms% "13888 1;13\
    892 -1;26225 -1;29424 -1;31818 -1;34207 -1;29956 -1;35968 -1;39836 -1;40213 -1;37144 -1;39\
    616 -1;40057 -1;40702 -1;41505 -1;44481 -1;44610 -1;44689 -1;33682 -1;41274 -1;45180 -1;45\
    466 -1;36427 -1;42406 -1;45741 -1;46267 -1;42240 -1;46469 -1;46608 -1;46688 -1;43098 -1;46\
    869 -1;46935 -1;47023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13892 B15936.89;26225 B15936.138;29424 B15936.92;31818 B15936.123;34207 B15936.93;29956 B\
      15936.139;35968 B15936.96;39836 B15936.125;40213 B15936.97;37144 B15936.140;39616 B15936\
      .100;40057 B15936.127;40702 B15936.101;41505 B15936.167;44481 B15936.104;44610 B15936.12\
      9;44689 B15936.105;33682 B15936.142;41274 B15936.108;45180 B15936.131;45466 B15936.109;3\
      6427 B15936.143;42406 B15936.112;45741 B15936.133;46267 B15936.113;42240 B15936.144;4646\
      9 B15936.116;46608 B15936.135;46688 B15936.117;43098 B15936.168;46869 B15936.120;46935 B\
      15936.137;47023 B15936.121"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13888 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-731471) 67108864, degreeTerms% "13888 1;13\
    891 -1;26248 -1;29431 -1;31828 -1;34217 -1;29956 -1;35968 -1;39836 -1;40213 -1;37135 -1;39\
    636 -1;40069 -1;40719 -1;41505 -1;44481 -1;44610 -1;44689 -1;33691 -1;41311 -1;45218 -1;45\
    477 -1;36427 -1;42406 -1;45741 -1;46267 -1;42234 -1;46481 -1;46620 -1;46700 -1;43098 -1;46\
    869 -1;46935 -1;47023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13891 B15936.89;26248 B15936.146;29431 B15936.94;31828 B15936.124;34217 B15936.95;29956 B\
      15936.139;35968 B15936.96;39836 B15936.125;40213 B15936.97;37135 B15936.147;39636 B15936\
      .102;40069 B15936.128;40719 B15936.103;41505 B15936.167;44481 B15936.104;44610 B15936.12\
      9;44689 B15936.105;33691 B15936.148;41311 B15936.110;45218 B15936.132;45477 B15936.111;3\
      6427 B15936.143;42406 B15936.112;45741 B15936.133;46267 B15936.113;42234 B15936.162;4648\
      1 B15936.118;46620 B15936.136;46700 B15936.119;43098 B15936.168;46869 B15936.120;46935 B\
      15936.137;47023 B15936.121"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13888 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-890643) 67108864, degreeTerms% "13888 1;13\
    890 -1;30336 -1;31555 -1;31922 -1;34479 -1;37144 -1;39616 -1;40057 -1;40702 -1;37135 -1;39\
    636 -1;40069 -1;40719 -1;41505 -1;44481 -1;44610 -1;44689 -1;39923 -1;45648 -1;45791 -1;45\
    915 -1;42240 -1;46469 -1;46608 -1;46688 -1;42234 -1;46481 -1;46620 -1;46700 -1;43098 -1;46\
    869 -1;46935 -1;47023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13890 B15936.89;30336 B15936.169;31555 B15936.98;31922 B15936.126;34479 B15936.99;37144 B15936\
    .140;39616 B15936.100;40057 B15936.127;40702 B15936.101;37135 B15936.147;39636 B15936.102;4006\
    9 B15936.128;40719 B15936.103;41505 B15936.167;44481 B15936.104;44610 B15936.129;44689 B15936.\
    105;39923 B15936.170;45648 B15936.114;45791 B15936.166;45915 B15936.115;42240 B15936.144;4646\
    9 B15936.116;46608 B15936.135;46688 B15936.117;42234 B15936.162;46481 B15936.118;46620 B15936.\
    136;46700 B15936.119;43098 B15936.168;46869 B15936.120;46935 B15936.137;47023 B15936.121"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13888 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1629235) 67108864, degreeTerms% "13888 1;1\
    3889 -1;31005 -1;38414 -1;43964 -1;44985 -1;33682 -1;41274 -1;45180 -1;45466 -1;33691 -1;4\
    1311 -1;45218 -1;45477 -1;36427 -1;42406 -1;45741 -1;46267 -1;39923 -1;45648 -1;45791 -1;4\
    5915 -1;42240 -1;46469 -1;46608 -1;46688 -1;42234 -1;46481 -1;46620 -1;46700 -1;43098 -1;4\
    6869 -1;46935 -1;47023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13889 B15936.89;31005 B15936.152;38414 B15936.106;43964 B15936.130;44985 B15936.107;33682 B159\
    36.142;41274 B15936.108;45180 B15936.131;45466 B15936.109;33691 B15936.148;41311 B15936.110;45\
    218 B15936.132;45477 B15936.111;36427 B15936.143;42406 B15936.112;45741 B15936.133;46267 B1593\
    6.113;39923 B15936.170;45648 B15936.114;45791 B15936.166;45915 B15936.115;42240 B15936.144;464\
    69 B15936.116;46608 B15936.135;46688 B15936.117;42234 B15936.162;46481 B15936.118;46620 B15936\
    .136;46700 B15936.119;43098 B15936.168;46869 B15936.120;46935 B15936.137;47023 B15936.121"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13895 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-362339) 67108864, degreeTerms% "13895 1;13900 \
    -1;23087 -1;24026 -1;29436 -2;34220 -2;35976 -1;40223 -1;31541 -1;34460 -1;39618 -2;40703 -2;4\
    4483 -1;44690 -1;38415 -1;44986 -1;41340 -2;45506 -2;42448 -1;46290 -1;45625 -1;45895 -1;4648\
    3 -2;46702 -2;46872 -1;47024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13900 B15936.89;23087 B15936.90;24026 B15936.91;29436 B15936.92;34220 B15936.93;29436 B15936.9\
    4;34220 B15936.95;35976 B15936.96;40223 B15936.97;31541 B15936.98;34460 B15936.99;39618 B15936\
    .100;40703 B15936.101;39618 B15936.102;40703 B15936.103;44483 B15936.104;44690 B15936.105;3841\
    5 B15936.106;44986 B15936.107;41340 B15936.108;45506 B15936.109;41340 B15936.110;45506 B15936.\
    111;42448 B15936.112;46290 B15936.113;45625 B15936.114;45895 B15936.115;46483 B15936.153;4670\
    2 B15936.117;46483 B15936.118;46702 B15936.119;46872 B15936.154;47024 B15936.121"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13895 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1059647) 67108864, degreeTerms% "13895 1;1\
    3899 -1;23359 -1;24026 -1;31841 -2;34220 -2;39837 -1;40223 -1;31914 -1;34460 -1;40059 -2;4\
    0703 -2;44612 -1;44690 -1;43965 -1;44986 -1;45241 -2;45506 -2;45767 -1;46290 -1;45774 -1;4\
    5895 -1;46609 -2;46702 -2;46936 -1;47024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13899 B15936.89;23359 B15936.122;24026 B15936.91;31841 B15936.123;34220 B15936.93;31841 B\
      15936.124;34220 B15936.95;39837 B15936.125;40223 B15936.97;31914 B15936.126;34460 B15936\
      .99;40059 B15936.127;40703 B15936.101;40059 B15936.128;40703 B15936.103;44612 B15936.129\
      \x3b44690 B15936.105;43965 B15936.130;44986 B15936.107;45241 B15936.131;45506 B15936.109\
      \x3b45241 B15936.132;45506 B15936.111;45767 B15936.133;46290 B15936.113;45774 B15936.165\
      \x3b45895 B15936.115;46609 B15936.135;46702 B15936.117;46609 B15936.157;46702 B15936.119\
      \x3b46936 B15936.137;47024 B15936.121"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16112
end
end
