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
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/


@[expose] public section

/- ENReplay.Batches.Degree.B0240 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15360


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13089 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-39359) 8388608, degreeTerms% "13089 1;1309\
    3 -1;22410 -1;25462 -1;31683 -1;32975 -2;28714 -1;35228 -1;38972 -1;39625 -2;28738 -1;3524\
    1 -1;38984 -1;39648 -2;38618 -1;44094 -1;44356 -1;44489 -2;23849 -1;44834 -1;44937 -1;3367\
    0 -1;45188 -1;45360 -1;33694 -1;45220 -1;45390 -1;40473 -1;45842 -1;46080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13093 B15360.0;22410 B15360.1;23849 B15360.2;25462 B15360.3;32975 B15360.4;28714 B15360.5;3367\
    0 B15360.6;35228 B15360.7;39625 B15360.8;28738 B15360.9;33694 B15360.10;35241 B15360.11;39648 \
    B15360.12;38618 B15360.13;40473 B15360.14;44094 B15360.15;44489 B15360.16;31683 B15360.17;4483\
    4 B15360.18;32975 B15360.19;44937 B15360.20;38972 B15360.21;45188 B15360.22;39625 B15360.23;45\
    360 B15360.24;38984 B15360.25;45220 B15360.26;39648 B15360.27;45390 B15360.28;44356 B15360.29;\
    45842 B15360.30;44489 B15360.31;46080 B15360.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13089 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (43087) 67108864, degreeTerms% "13089 1;13092 -1;\
    26028 -1;28714 -2;31749 -2;33670 -2;35228 -1;38972 -2;39625 -2;37016 -1;38618 -2;39921 -2;4047\
    3 -2;44094 -1;44356 -2;44489 -2;45109 -1;45188 -2;45360 -1;45790 -1;45842 -2;46080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13092 B15360.33;26028 B15360.34;28714 B15360.5;31749 B15360.35;33670 B15360.6;28714 B15360.36;\
    35228 B15360.7;38972 B15360.37;39625 B15360.8;37016 B15360.38;38618 B15360.13;39921 B15360.39;\
    40473 B15360.14;38618 B15360.40;44094 B15360.15;44356 B15360.41;44489 B15360.16;31749 B15360.4\
    2;38972 B15360.21;45109 B15360.43;45188 B15360.22;33670 B15360.44;39625 B15360.23;45188 B15360\
    .45;45360 B15360.24;39921 B15360.46;44356 B15360.29;45790 B15360.47;45842 B15360.30;40473 B153\
    60.48;44489 B15360.31;45842 B15360.49;46080 B15360.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13089 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-537465) 67108864, degreeTerms% "13089 1;13091 -\
    1;26058 -1;28738 -2;31764 -2;33694 -2;35241 -1;38984 -2;39648 -2;37016 -1;38618 -2;39921 -2;40\
    473 -2;44094 -1;44356 -2;44489 -2;45123 -1;45220 -2;45390 -1;45790 -1;45842 -2;46080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13091 B15360.33;26058 B15360.50;28738 B15360.9;31764 B15360.51;33694 B15360.10;28738 B153\
      60.52;35241 B15360.11;38984 B15360.53;39648 B15360.12;37016 B15360.38;38618 B15360.13;39\
      921 B15360.39;40473 B15360.14;38618 B15360.40;44094 B15360.15;44356 B15360.41;44489 B153\
      60.16;31764 B15360.54;38984 B15360.25;45123 B15360.55;45220 B15360.26;33694 B15360.56;39\
      648 B15360.27;45220 B15360.57;45390 B15360.28;39921 B15360.46;44356 B15360.29;45790 B153\
      60.47;45842 B15360.30;40473 B15360.48;44489 B15360.31;45842 B15360.49;46080 B15360.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13089 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-439611) 67108864, degreeTerms% "13089 1;13090 -\
    1;23270 -1;31683 -1;43859 -1;44834 -2;23849 -1;32975 -1;44937 -1;31749 -1;38972 -1;45109 -1;45\
    188 -2;33670 -1;39625 -1;45360 -1;31764 -1;38984 -1;45123 -1;45220 -2;33694 -1;39648 -1;45390 \
    -1;39921 -1;44356 -1;45790 -1;45842 -2;40473 -1;44489 -1;46080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13090 B15360.0;23270 B15360.58;23849 B15360.2;31683 B15360.59;32975 B15360.4;31749 B15360\
      .35;33670 B15360.6;38972 B15360.37;39625 B15360.8;31764 B15360.51;33694 B15360.10;38984 \
      B15360.53;39648 B15360.12;39921 B15360.39;40473 B15360.14;44356 B15360.41;44489 B15360.1\
      6;43859 B15360.60;44834 B15360.18;44834 B15360.61;44937 B15360.20;45109 B15360.43;45188 \
      B15360.22;45188 B15360.45;45360 B15360.24;45123 B15360.55;45220 B15360.26;45220 B15360.5\
      7;45390 B15360.28;45790 B15360.47;45842 B15360.30;45842 B15360.49;46080 B15360.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13094 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-651833) 33554432, degreeTerms% "13094 1;13097 -\
    1;22411 -1;23850 -1;25463 -1;32976 -2;28719 -1;33673 -1;35230 -2;39627 -2;28733 -1;33691 -1;39\
    646 -2;38620 -1;40474 -1;44095 -1;44490 -2;31684 -1;44836 -1;44940 -1;38982 -1;45190 -1;45363 \
    -2;38974 -1;45218 -1;44357 -1;45843 -1;46081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13097 B15360.62;22411 B15360.1;23850 B15360.2;25463 B15360.3;32976 B15360.4;28719 B15360.5;336\
    73 B15360.6;35230 B15360.7;39627 B15360.8;28733 B15360.9;33691 B15360.10;35230 B15360.63;3964\
    6 B15360.12;38620 B15360.13;40474 B15360.14;44095 B15360.15;44490 B15360.16;31684 B15360.17;44\
    836 B15360.18;32976 B15360.64;44940 B15360.20;38982 B15360.21;45190 B15360.22;39646 B15360.23;\
    45363 B15360.24;38974 B15360.25;45218 B15360.26;39627 B15360.27;45363 B15360.65;44357 B15360.6\
    6;45843 B15360.30;44490 B15360.67;46081 B15360.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13094 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-890089) 33554432, degreeTerms% "13094 1;13095 -\
    1;23271 -1;23850 -1;31684 -1;32976 -1;31752 -1;33673 -1;38974 -1;39627 -1;31757 -1;33691 -1;38\
    982 -1;39646 -1;39923 -1;40474 -1;44357 -1;44490 -1;43860 -1;44836 -2;44940 -1;45113 -2;45190 \
    -2;45218 -2;45363 -2;45791 -1;45843 -2;46081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13095 B15360.62;23271 B15360.58;23850 B15360.2;31684 B15360.68;32976 B15360.4;31752 B15360.69;\
    33673 B15360.6;38974 B15360.37;39627 B15360.8;31757 B15360.70;33691 B15360.10;38982 B15360.53;\
    39646 B15360.12;39923 B15360.39;40474 B15360.14;44357 B15360.41;44490 B15360.16;43860 B15360.6\
    0;44836 B15360.18;44836 B15360.71;44940 B15360.20;45113 B15360.72;45190 B15360.22;45218 B15360\
    .45;45363 B15360.24;45113 B15360.73;45218 B15360.26;45190 B15360.57;45363 B15360.65;45791 B153\
    60.47;45843 B15360.30;45843 B15360.74;46081 B15360.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13094 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-651833) 33554432, degreeTerms% "13094 1;13097 -\
    1;22411 -1;25463 -1;31684 -1;32976 -2;28733 -1;35230 -2;38974 -1;39627 -2;28719 -1;38982 -1;39\
    646 -2;38620 -1;44095 -1;44357 -1;44490 -2;23850 -1;44836 -1;44940 -1;33691 -1;45218 -1;45363 \
    -2;33673 -1;45190 -1;40474 -1;45843 -1;46081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13097 B15360.62;22411 B15360.1;23850 B15360.2;25463 B15360.3;32976 B15360.4;28719 B15360.5;336\
    73 B15360.6;35230 B15360.7;39627 B15360.8;28733 B15360.9;33691 B15360.10;35230 B15360.63;3964\
    6 B15360.12;38620 B15360.13;40474 B15360.14;44095 B15360.15;44490 B15360.16;31684 B15360.17;44\
    836 B15360.18;32976 B15360.64;44940 B15360.20;38982 B15360.21;45190 B15360.22;39646 B15360.23;\
    45363 B15360.24;38974 B15360.25;45218 B15360.26;39627 B15360.27;45363 B15360.65;44357 B15360.6\
    6;45843 B15360.30;44490 B15360.67;46081 B15360.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13094 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-913889) 67108864, degreeTerms% "13094 1;13096 -\
    1;26035 -1;28719 -1;31752 -1;33673 -1;28733 -1;35230 -1;38974 -1;39627 -1;37019 -1;38620 -2;39\
    923 -2;40474 -2;44095 -1;44357 -2;44490 -2;31757 -1;38982 -1;45113 -1;45190 -1;33691 -1;39646 \
    -1;45218 -1;45363 -1;45791 -1;45843 -2;46081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13096 B15360.62;26035 B15360.34;28719 B15360.5;31752 B15360.69;33673 B15360.6;28733 B15360.36;\
    35230 B15360.7;38974 B15360.37;39627 B15360.8;37019 B15360.38;38620 B15360.13;39923 B15360.39;\
    40474 B15360.14;38620 B15360.75;44095 B15360.15;44357 B15360.41;44490 B15360.16;31757 B15360.4\
    2;38982 B15360.21;45113 B15360.72;45190 B15360.22;33691 B15360.44;39646 B15360.23;45218 B15360\
    .45;45363 B15360.24;39923 B15360.76;44357 B15360.66;45791 B15360.47;45843 B15360.30;40474 B153\
    60.77;44490 B15360.67;45843 B15360.74;46081 B15360.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13094 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-913889) 67108864, degreeTerms% "13094 1;13096 -\
    1;26035 -1;28733 -1;31757 -1;33691 -1;28719 -1;35230 -1;38982 -1;39646 -1;37019 -1;38620 -2;39\
    923 -2;40474 -2;44095 -1;44357 -2;44490 -2;31752 -1;38974 -1;45113 -1;45218 -1;33673 -1;39627 \
    -1;45190 -1;45363 -1;45791 -1;45843 -2;46081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13096 B15360.62;26035 B15360.34;28719 B15360.5;31752 B15360.69;33673 B15360.6;28733 B15360.36;\
    35230 B15360.7;38974 B15360.37;39627 B15360.8;37019 B15360.38;38620 B15360.13;39923 B15360.39;\
    40474 B15360.14;38620 B15360.75;44095 B15360.15;44357 B15360.41;44490 B15360.16;31757 B15360.4\
    2;38982 B15360.21;45113 B15360.72;45190 B15360.22;33691 B15360.44;39646 B15360.23;45218 B15360\
    .45;45363 B15360.24;39923 B15360.76;44357 B15360.66;45791 B15360.47;45843 B15360.30;40474 B153\
    60.77;44490 B15360.67;45843 B15360.74;46081 B15360.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13094 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-890089) 33554432, degreeTerms% "13094 1;13095 -\
    1;23271 -1;31684 -1;43860 -1;44836 -2;23850 -1;32976 -1;44940 -1;31757 -1;38982 -1;45113 -2;45\
    190 -2;33691 -1;39646 -1;45218 -2;45363 -2;31752 -1;38974 -1;33673 -1;39627 -1;39923 -1;44357 \
    -1;45791 -1;45843 -2;40474 -1;44490 -1;46081 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13095 B15360.62;23271 B15360.58;23850 B15360.2;31684 B15360.68;32976 B15360.4;31752 B15360.69;\
    33673 B15360.6;38974 B15360.37;39627 B15360.8;31757 B15360.70;33691 B15360.10;38982 B15360.53;\
    39646 B15360.12;39923 B15360.39;40474 B15360.14;44357 B15360.41;44490 B15360.16;43860 B15360.6\
    0;44836 B15360.18;44836 B15360.71;44940 B15360.20;45113 B15360.72;45190 B15360.22;45218 B15360\
    .45;45363 B15360.24;45113 B15360.73;45218 B15360.26;45190 B15360.57;45363 B15360.65;45791 B153\
    60.47;45843 B15360.30;45843 B15360.74;46081 B15360.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13098 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-611061) 67108864, degreeTerms% "13098 1;13\
    104 -1;22412 -1;23851 -1;25466 -1;32978 -1;28715 -1;33671 -1;35231 -1;39629 -1;28734 -1;33\
    692 -1;35243 -1;39650 -1;38617 -1;40472 -1;44096 -1;44491 -1;31686 -1;44837 -1;33012 -1;44\
    941 -1;39021 -1;45192 -1;39685 -1;45365 -1;39028 -1;45222 -1;39692 -1;45392 -1;44395 -1;45\
    844 -1;44516 -1;46082 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13104 B15360.33;22412 B15360.1;23851 B15360.2;25466 B15360.3;32978 B15360.4;28715 B15360.5;336\
    71 B15360.6;35231 B15360.7;39629 B15360.8;28734 B15360.9;33692 B15360.10;35243 B15360.11;3965\
    0 B15360.12;38617 B15360.13;40472 B15360.14;44096 B15360.15;44491 B15360.16;31686 B15360.17;44\
    837 B15360.18;33012 B15360.19;44941 B15360.20;39021 B15360.21;45192 B15360.22;39685 B15360.23;\
    45365 B15360.24;39028 B15360.25;45222 B15360.26;39692 B15360.27;45392 B15360.28;44395 B15360.2\
    9;45844 B15360.30;44516 B15360.31;46082 B15360.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13098 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1110909) 67108864, degreeTerms% "13098 1;1\
    3103 -1;23272 -1;23851 -1;31694 -1;32978 -1;31750 -1;33671 -1;38976 -1;39629 -1;31762 -1;3\
    3692 -1;38986 -1;39650 -1;39920 -1;40472 -1;44360 -1;44491 -1;43861 -1;44837 -1;44851 -1;4\
    4941 -1;45111 -1;45192 -1;45230 -1;45365 -1;45123 -1;45222 -1;45243 -1;45392 -1;45792 -1;4\
    5844 -1;45882 -1;46082 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13103 B15360.33;23272 B15360.58;23851 B15360.2;31694 B15360.59;32978 B15360.4;31750 B15360.35;\
    33671 B15360.6;38976 B15360.37;39629 B15360.8;31762 B15360.51;33692 B15360.10;38986 B15360.53;\
    39650 B15360.12;39920 B15360.39;40472 B15360.14;44360 B15360.41;44491 B15360.16;43861 B15360.6\
    0;44837 B15360.18;44851 B15360.61;44941 B15360.20;45111 B15360.43;45192 B15360.22;45230 B15360\
    .45;45365 B15360.24;45123 B15360.78;45222 B15360.26;45243 B15360.57;45392 B15360.28;45792 B153\
    60.47;45844 B15360.30;45882 B15360.49;46082 B15360.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13098 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-31413) 8388608, degreeTerms% "13098 1;1310\
    2 -1;22433 -1;25466 -1;31694 -1;32978 -1;28755 -1;35231 -1;38976 -1;39629 -1;28764 -1;3524\
    3 -1;38986 -1;39650 -1;38653 -1;44096 -1;44360 -1;44491 -1;23869 -1;33012 -1;44851 -1;4494\
    1 -1;33731 -1;39685 -1;45230 -1;45365 -1;33736 -1;39692 -1;45243 -1;45392 -1;40499 -1;4451\
    6 -1;45882 -1;46082 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13102 B15360.33;22433 B15360.79;25466 B15360.3;31694 B15360.59;32978 B15360.4;28755 B15360.36;\
    35231 B15360.7;38976 B15360.37;39629 B15360.8;28764 B15360.52;35243 B15360.11;38986 B15360.53;\
    39650 B15360.12;38653 B15360.40;44096 B15360.15;44360 B15360.41;44491 B15360.16;23869 B15360.8\
    0;33012 B15360.19;44851 B15360.61;44941 B15360.20;33731 B15360.44;39685 B15360.23;45230 B15360\
    .45;45365 B15360.24;33736 B15360.56;39692 B15360.27;45243 B15360.57;45392 B15360.28;40499 B153\
    60.48;44516 B15360.31;45882 B15360.49;46082 B15360.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13098 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-44757) 67108864, degreeTerms% "13098 1;13101 -\
    1;26029 -1;28715 -1;31750 -1;33671 -1;28755 -1;35231 -1;38976 -1;39629 -1;37010 -1;38617 -1;39\
    920 -1;40472 -1;38653 -1;44096 -1;44360 -1;44491 -1;31754 -1;39021 -1;45111 -1;45192 -1;33731 \
    -1;39685 -1;45230 -1;45365 -1;39935 -1;44395 -1;45792 -1;45844 -1;40499 -1;44516 -1;45882 -1;4\
    6082 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13101 B15360.33;26029 B15360.34;28715 B15360.5;31750 B15360.35;33671 B15360.6;28755 B15360.36;\
    35231 B15360.7;38976 B15360.37;39629 B15360.8;37010 B15360.38;38617 B15360.13;39920 B15360.39;\
    40472 B15360.14;38653 B15360.40;44096 B15360.15;44360 B15360.41;44491 B15360.16;31754 B15360.4\
    2;39021 B15360.21;45111 B15360.43;45192 B15360.22;33731 B15360.44;39685 B15360.23;45230 B15360\
    .45;45365 B15360.24;39935 B15360.46;44395 B15360.29;45792 B15360.47;45844 B15360.30;40499 B153\
    60.48;44516 B15360.31;45882 B15360.49;46082 B15360.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13098 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-660669) 67108864, degreeTerms% "13098 1;13\
    100 -1;26041 -1;28734 -1;31762 -1;33692 -1;28764 -1;35243 -1;38986 -1;39650 -1;37010 -1;38\
    617 -1;39920 -1;40472 -1;38653 -1;44096 -1;44360 -1;44491 -1;31764 -1;39028 -1;45123 -1;45\
    222 -1;33736 -1;39692 -1;45243 -1;45392 -1;39935 -1;44395 -1;45792 -1;45844 -1;40499 -1;44\
    516 -1;45882 -1;46082 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13100 B15360.33;26041 B15360.50;28734 B15360.9;31762 B15360.51;33692 B15360.10;28764 B153\
      60.52;35243 B15360.11;38986 B15360.53;39650 B15360.12;37010 B15360.38;38617 B15360.13;39\
      920 B15360.39;40472 B15360.14;38653 B15360.40;44096 B15360.15;44360 B15360.41;44491 B153\
      60.16;31764 B15360.81;39028 B15360.25;45123 B15360.78;45222 B15360.26;33736 B15360.56;39\
      692 B15360.27;45243 B15360.57;45392 B15360.28;39935 B15360.46;44395 B15360.29;45792 B153\
      60.47;45844 B15360.30;40499 B15360.48;44516 B15360.31;45882 B15360.49;46082 B15360.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13098 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1469977) 67108864, degreeTerms% "13098 1;1\
    3099 -1;23278 -1;31686 -1;43861 -1;44837 -1;23869 -1;33012 -1;44851 -1;44941 -1;31754 -1;3\
    9021 -1;45111 -1;45192 -1;33731 -1;39685 -1;45230 -1;45365 -1;31764 -1;39028 -1;45123 -1;4\
    5222 -1;33736 -1;39692 -1;45243 -1;45392 -1;39935 -1;44395 -1;45792 -1;45844 -1;40499 -1;4\
    4516 -1;45882 -1;46082 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13099 B15360.33;23278 B15360.82;31686 B15360.17;43861 B15360.60;44837 B15360.18;23869 B15360.8\
    0;33012 B15360.19;44851 B15360.61;44941 B15360.20;31754 B15360.42;39021 B15360.21;45111 B15360\
    .43;45192 B15360.22;33731 B15360.44;39685 B15360.23;45230 B15360.45;45365 B15360.24;31764 B153\
    60.81;39028 B15360.25;45123 B15360.78;45222 B15360.26;33736 B15360.56;39692 B15360.27;45243 B1\
    5360.57;45392 B15360.28;39935 B15360.46;44395 B15360.29;45792 B15360.47;45844 B15360.30;40499 \
    B15360.48;44516 B15360.31;45882 B15360.49;46082 B15360.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15376


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13105 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1995199) 67108864, degreeTerms% "13105 1;13110 \
    -1;22413 -1;23852 -1;25467 -1;32987 -1;28739 -2;33704 -2;35233 -2;39651 -2;38637 -1;40484 -1;4\
    4098 -1;44492 -1;31650 -1;44840 -1;32994 -1;44953 -1;38996 -2;45207 -2;39660 -2;45380 -2;4436\
    9 -1;45845 -1;44498 -1;46083 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13110 B15360.33;22413 B15360.1;23852 B15360.2;25467 B15360.3;32987 B15360.4;28739 B15360.5;337\
    04 B15360.6;35233 B15360.7;39651 B15360.8;28739 B15360.9;33704 B15360.10;35233 B15360.11;3965\
    1 B15360.12;38637 B15360.13;40484 B15360.14;44098 B15360.15;44492 B15360.16;31650 B15360.17;44\
    840 B15360.18;32994 B15360.19;44953 B15360.20;38996 B15360.21;45207 B15360.22;39660 B15360.23;\
    45380 B15360.24;38996 B15360.25;45207 B15360.26;39660 B15360.27;45380 B15360.28;44369 B15360.2\
    9;45845 B15360.30;44498 B15360.31;46083 B15360.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13105 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-360241) 16777216, degreeTerms% "13105 1;13109 -\
    1;23273 -1;23852 -1;31695 -1;32987 -1;31765 -2;33704 -2;38987 -2;39651 -2;39930 -1;40484 -1;44\
    361 -1;44492 -1;43840 -1;44840 -1;44854 -1;44953 -1;45116 -2;45207 -2;45234 -2;45380 -2;45793 \
    -1;45845 -1;45873 -1;46083 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13109 B15360.33;23273 B15360.58;23852 B15360.2;31695 B15360.59;32987 B15360.4;31765 B15360.69;\
    33704 B15360.6;38987 B15360.37;39651 B15360.8;31765 B15360.51;33704 B15360.10;38987 B15360.53;\
    39651 B15360.12;39930 B15360.39;40484 B15360.14;44361 B15360.41;44492 B15360.16;43840 B15360.8\
    3;44840 B15360.18;44854 B15360.61;44953 B15360.20;45116 B15360.84;45207 B15360.22;45234 B15360\
    .45;45380 B15360.24;45116 B15360.55;45207 B15360.26;45234 B15360.57;45380 B15360.28;45793 B153\
    60.47;45845 B15360.30;45873 B15360.49;46083 B15360.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13105 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-358693) 8388608, degreeTerms% "13105 1;1310\
    8 -1;22424 -1;25467 -1;31695 -1;32987 -1;28769 -2;35233 -2;38987 -2;39651 -2;38643 -1;4409\
    8 -1;44361 -1;44492 -1;23859 -1;32994 -1;44854 -1;44953 -1;33712 -2;39660 -2;45234 -2;4538\
    0 -2;40489 -1;44498 -1;45873 -1;46083 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13108 B15360.33;22424 B15360.79;25467 B15360.3;31695 B15360.59;32987 B15360.4;28769 B15360.36;\
    35233 B15360.7;38987 B15360.37;39651 B15360.8;28769 B15360.52;35233 B15360.11;38987 B15360.53;\
    39651 B15360.12;38643 B15360.40;44098 B15360.15;44361 B15360.41;44492 B15360.16;23859 B15360.8\
    0;32994 B15360.19;44854 B15360.61;44953 B15360.20;33712 B15360.44;39660 B15360.23;45234 B15360\
    .45;45380 B15360.24;33712 B15360.56;39660 B15360.27;45234 B15360.57;45380 B15360.28;40489 B153\
    60.48;44498 B15360.31;45873 B15360.49;46083 B15360.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13105 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-523497) 67108864, degreeTerms% "13105 1;13107 -\
    1;26052 -1;28739 -1;31765 -1;33704 -1;28769 -1;35233 -1;38987 -1;39651 -1;37033 -1;38637 -1;39\
    930 -1;40484 -1;38643 -1;44098 -1;44361 -1;44492 -1;31731 -1;38996 -1;45116 -1;45207 -1;33712 \
    -1;39660 -1;45234 -1;45380 -1;39892 -1;44369 -1;45793 -1;45845 -1;40489 -1;44498 -1;45873 -1;4\
    6083 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13107 B15360.85;26052 B15360.34;28739 B15360.5;31765 B15360.69;33704 B15360.6;28769 B15360.36;\
    35233 B15360.7;38987 B15360.37;39651 B15360.8;37033 B15360.38;38637 B15360.13;39930 B15360.39;\
    40484 B15360.14;38643 B15360.40;44098 B15360.15;44361 B15360.41;44492 B15360.16;31731 B15360.8\
    6;38996 B15360.21;45116 B15360.84;45207 B15360.22;33712 B15360.44;39660 B15360.23;45234 B15360\
    .45;45380 B15360.24;39892 B15360.46;44369 B15360.29;45793 B15360.47;45845 B15360.30;40489 B153\
    60.48;44498 B15360.31;45873 B15360.49;46083 B15360.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-523497) 67108864, degreeTerms% "13105 1;13107 -\
    1;26052 -1;28739 -1;31765 -1;33704 -1;28769 -1;35233 -1;38987 -1;39651 -1;37033 -1;38637 -1;39\
    930 -1;40484 -1;38643 -1;44098 -1;44361 -1;44492 -1;31731 -1;38996 -1;45116 -1;45207 -1;33712 \
    -1;39660 -1;45234 -1;45380 -1;39892 -1;44369 -1;45793 -1;45845 -1;40489 -1;44498 -1;45873 -1;4\
    6083 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13105 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-92013) 4194304, degreeTerms% "13105 1;1310\
    6 -1;23241 -1;31650 -1;43840 -1;44840 -1;23859 -1;32994 -1;44854 -1;44953 -1;31731 -2;3899\
    6 -2;45116 -2;45207 -2;33712 -2;39660 -2;45234 -2;45380 -2;39892 -1;44369 -1;45793 -1;4584\
    5 -1;40489 -1;44498 -1;45873 -1;46083 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13106 B15360.33;23241 B15360.82;31650 B15360.17;43840 B15360.83;44840 B15360.18;23859 B15360.8\
    0;32994 B15360.19;44854 B15360.61;44953 B15360.20;31731 B15360.86;38996 B15360.21;45116 B15360\
    .84;45207 B15360.22;33712 B15360.44;39660 B15360.23;45234 B15360.45;45380 B15360.24;31731 B153\
    60.54;38996 B15360.25;45116 B15360.55;45207 B15360.26;33712 B15360.56;39660 B15360.27;45234 B1\
    5360.57;45380 B15360.28;39892 B15360.46;44369 B15360.29;45793 B15360.47;45845 B15360.30;40489 \
    B15360.48;44498 B15360.31;45873 B15360.49;46083 B15360.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13111 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-142777) 16777216, degreeTerms% "13111 1;13114 -\
    1;22415 -1;23854 -1;25469 -1;32988 -2;28744 -2;33705 -2;35235 -2;39652 -4;38638 -1;40485 -1;44\
    099 -1;44493 -2;31657 -1;44843 -1;44954 -1;38988 -2;45210 -2;45382 -2;44362 -1;45849 -1;46084 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13114 B15360.0;22415 B15360.1;23854 B15360.2;25469 B15360.3;32988 B15360.4;28744 B15360.5;3370\
    5 B15360.6;35235 B15360.7;39652 B15360.8;28744 B15360.9;33705 B15360.10;35235 B15360.11;39652 \
    B15360.12;38638 B15360.13;40485 B15360.14;44099 B15360.15;44493 B15360.16;31657 B15360.17;4484\
    3 B15360.18;32988 B15360.19;44954 B15360.20;38988 B15360.21;45210 B15360.22;39652 B15360.23;45\
    382 B15360.24;38988 B15360.25;45210 B15360.26;39652 B15360.27;45382 B15360.28;44362 B15360.29;\
    45849 B15360.30;44493 B15360.31;46084 B15360.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13111 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (796959) 67108864, degreeTerms% "13111 1;1311\
    2 -1;23246 -1;23854 -1;31657 -1;32988 -1;31736 -2;33705 -2;38988 -2;39652 -2;39897 -1;4048\
    5 -1;44362 -1;44493 -1;43842 -1;44843 -2;44954 -1;45118 -2;45210 -4;45382 -2;45797 -1;4584\
    9 -2;46084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13112 B15360.0;23246 B15360.58;23854 B15360.2;31657 B15360.59;32988 B15360.4;31736 B15360\
      .69;33705 B15360.6;38988 B15360.37;39652 B15360.8;31736 B15360.51;33705 B15360.10;38988 \
      B15360.53;39652 B15360.12;39897 B15360.39;40485 B15360.14;44362 B15360.41;44493 B15360.1\
      6;43842 B15360.60;44843 B15360.18;44843 B15360.61;44954 B15360.20;45118 B15360.84;45210 \
      B15360.22;45210 B15360.45;45382 B15360.24;45118 B15360.55;45210 B15360.26;45210 B15360.5\
      7;45382 B15360.28;45797 B15360.47;45849 B15360.30;45849 B15360.49;46084 B15360.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13111 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-142777) 16777216, degreeTerms% "13111 1;13114 -\
    1;22415 -1;25469 -1;31657 -1;32988 -2;28744 -2;35235 -2;38988 -2;39652 -4;38638 -1;44099 -1;44\
    362 -1;44493 -2;23854 -1;44843 -1;44954 -1;33705 -2;45210 -2;45382 -2;40485 -1;45849 -1;46084 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13114 B15360.0;22415 B15360.1;23854 B15360.2;25469 B15360.3;32988 B15360.4;28744 B15360.5;3370\
    5 B15360.6;35235 B15360.7;39652 B15360.8;28744 B15360.9;33705 B15360.10;35235 B15360.11;39652 \
    B15360.12;38638 B15360.13;40485 B15360.14;44099 B15360.15;44493 B15360.16;31657 B15360.17;4484\
    3 B15360.18;32988 B15360.19;44954 B15360.20;38988 B15360.21;45210 B15360.22;39652 B15360.23;45\
    382 B15360.24;38988 B15360.25;45210 B15360.26;39652 B15360.27;45382 B15360.28;44362 B15360.29;\
    45849 B15360.30;44493 B15360.31;46084 B15360.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13111 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (32897) 67108864, degreeTerms% "13111 1;13113 -1;\
    26054 -1;28744 -2;31736 -2;33705 -2;35235 -1;38988 -2;39652 -2;37034 -1;38638 -2;39897 -2;4048\
    5 -2;44099 -1;44362 -2;44493 -2;45118 -1;45210 -2;45382 -1;45797 -1;45849 -2;46084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13113 B15360.85;26054 B15360.34;28744 B15360.5;31736 B15360.69;33705 B15360.6;28744 B15360.36;\
    35235 B15360.7;38988 B15360.37;39652 B15360.8;37034 B15360.38;38638 B15360.13;39897 B15360.39;\
    40485 B15360.14;38638 B15360.40;44099 B15360.15;44362 B15360.41;44493 B15360.16;31736 B15360.8\
    6;38988 B15360.21;45118 B15360.84;45210 B15360.22;33705 B15360.44;39652 B15360.23;45210 B15360\
    .45;45382 B15360.24;39897 B15360.46;44362 B15360.29;45797 B15360.47;45849 B15360.30;40485 B153\
    60.48;44493 B15360.31;45849 B15360.49;46084 B15360.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (32897) 67108864, degreeTerms% "13111 1;1311\
    3 -1;26054 -1;28744 -2;31736 -2;33705 -2;35235 -1;38988 -2;39652 -2;37034 -1;38638 -2;3989\
    7 -2;40485 -2;44099 -1;44362 -2;44493 -2;45118 -1;45210 -2;45382 -1;45797 -1;45849 -2;4608\
    4 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13111 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (796959) 67108864, degreeTerms% "13111 1;13112 -\
    1;23246 -1;31657 -1;43842 -1;44843 -2;23854 -1;32988 -1;44954 -1;31736 -2;38988 -2;45118 -2;45\
    210 -4;33705 -2;39652 -2;45382 -2;39897 -1;44362 -1;45797 -1;45849 -2;40485 -1;44493 -1;46084 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13112 B15360.0;23246 B15360.58;23854 B15360.2;31657 B15360.59;32988 B15360.4;31736 B15360\
      .69;33705 B15360.6;38988 B15360.37;39652 B15360.8;31736 B15360.51;33705 B15360.10;38988 \
      B15360.53;39652 B15360.12;39897 B15360.39;40485 B15360.14;44362 B15360.41;44493 B15360.1\
      6;43842 B15360.60;44843 B15360.18;44843 B15360.61;44954 B15360.20;45118 B15360.84;45210 \
      B15360.22;45210 B15360.45;45382 B15360.24;45118 B15360.55;45210 B15360.26;45210 B15360.5\
      7;45382 B15360.28;45797 B15360.47;45849 B15360.30;45849 B15360.49;46084 B15360.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13115 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-555579) 33554432, degreeTerms% "13115 1;13120 \
    -1;22416 -1;23855 -1;25471 -1;32990 -1;28745 -2;33707 -2;35238 -2;39654 -2;38639 -1;40486 -1;4\
    4100 -1;44494 -1;31651 -1;44845 -1;32996 -1;44958 -1;38998 -2;45216 -2;39662 -2;45388 -2;4437\
    1 -1;45850 -1;44500 -1;46085 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13120 B15360.33;22416 B15360.1;23855 B15360.2;25471 B15360.3;32990 B15360.4;28745 B15360.5;337\
    07 B15360.6;35238 B15360.7;39654 B15360.8;28745 B15360.9;33707 B15360.10;35238 B15360.11;3965\
    4 B15360.12;38639 B15360.13;40486 B15360.14;44100 B15360.15;44494 B15360.16;31651 B15360.17;44\
    845 B15360.18;32996 B15360.19;44958 B15360.20;38998 B15360.21;45216 B15360.22;39662 B15360.23;\
    45388 B15360.24;38998 B15360.25;45216 B15360.26;39662 B15360.27;45388 B15360.28;44371 B15360.2\
    9;45850 B15360.30;44500 B15360.31;46085 B15360.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13115 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1979407) 67108864, degreeTerms% "13115 1;1\
    3119 -1;23253 -1;23855 -1;31665 -1;32990 -1;31746 -2;33707 -2;38990 -2;39654 -2;39912 -1;4\
    0486 -1;44364 -1;44494 -1;43835 -1;44845 -1;44856 -1;44958 -1;45121 -2;45216 -2;45240 -2;4\
    5388 -2;45798 -1;45850 -1;45874 -1;46085 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13119 B15360.33;23253 B15360.58;23855 B15360.2;31665 B15360.59;32990 B15360.4;31746 B15360.35;\
    33707 B15360.6;38990 B15360.37;39654 B15360.8;31746 B15360.70;33707 B15360.10;38990 B15360.53;\
    39654 B15360.12;39912 B15360.39;40486 B15360.14;44364 B15360.41;44494 B15360.16;43835 B15360.8\
    3;44845 B15360.18;44856 B15360.61;44958 B15360.20;45121 B15360.72;45216 B15360.22;45240 B15360\
    .45;45388 B15360.24;45121 B15360.78;45216 B15360.26;45240 B15360.57;45388 B15360.28;45798 B153\
    60.47;45850 B15360.30;45874 B15360.49;46085 B15360.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13115 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-372517) 67108864, degreeTerms% "13115 1;13118 \
    -1;22425 -1;25471 -1;31665 -1;32990 -1;28770 -2;35238 -2;38990 -2;39654 -2;38644 -1;44100 -1;4\
    4364 -1;44494 -1;23860 -1;32996 -1;44856 -1;44958 -1;33714 -2;39662 -2;45240 -2;45388 -2;4049\
    1 -1;44500 -1;45874 -1;46085 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13118 B15360.33;22425 B15360.79;25471 B15360.3;31665 B15360.59;32990 B15360.4;28770 B15360.36;\
    35238 B15360.7;38990 B15360.37;39654 B15360.8;28770 B15360.52;35238 B15360.11;38990 B15360.53;\
    39654 B15360.12;38644 B15360.40;44100 B15360.15;44364 B15360.41;44494 B15360.16;23860 B15360.8\
    0;32996 B15360.19;44856 B15360.61;44958 B15360.20;33714 B15360.44;39662 B15360.23;45240 B15360\
    .45;45388 B15360.24;33714 B15360.56;39662 B15360.27;45240 B15360.57;45388 B15360.28;40491 B153\
    60.48;44500 B15360.31;45874 B15360.49;46085 B15360.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13115 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1308671) 67108864, degreeTerms% "13115 1;1\
    3117 -1;26056 -1;28745 -1;31746 -1;33707 -1;28770 -1;35238 -1;38990 -1;39654 -1;37035 -1;3\
    8639 -1;39912 -1;40486 -1;38644 -1;44100 -1;44364 -1;44494 -1;31732 -1;38998 -1;45121 -1;4\
    5216 -1;33714 -1;39662 -1;45240 -1;45388 -1;39894 -1;44371 -1;45798 -1;45850 -1;40491 -1;4\
    4500 -1;45874 -1;46085 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13117 B15360.85;26056 B15360.34;28745 B15360.5;31746 B15360.35;33707 B15360.6;28770 B15360.36;\
    35238 B15360.7;38990 B15360.37;39654 B15360.8;37035 B15360.38;38639 B15360.13;39912 B15360.39;\
    40486 B15360.14;38644 B15360.40;44100 B15360.15;44364 B15360.41;44494 B15360.16;31732 B15360.4\
    2;38998 B15360.21;45121 B15360.72;45216 B15360.22;33714 B15360.44;39662 B15360.23;45240 B15360\
    .45;45388 B15360.24;39894 B15360.46;44371 B15360.29;45798 B15360.47;45850 B15360.30;40491 B153\
    60.48;44500 B15360.31;45874 B15360.49;46085 B15360.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15392


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13115 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1308671) 67108864, degreeTerms% "13115 1;13\
    117 -1;26056 -1;28745 -1;31746 -1;33707 -1;28770 -1;35238 -1;38990 -1;39654 -1;37035 -1;38\
    639 -1;39912 -1;40486 -1;38644 -1;44100 -1;44364 -1;44494 -1;31732 -1;38998 -1;45121 -1;45\
    216 -1;33714 -1;39662 -1;45240 -1;45388 -1;39894 -1;44371 -1;45798 -1;45850 -1;40491 -1;44\
    500 -1;45874 -1;46085 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13117 B15360.85;26056 B15360.34;28745 B15360.5;31746 B15360.35;33707 B15360.6;28770 B15360.36;\
    35238 B15360.7;38990 B15360.37;39654 B15360.8;37035 B15360.38;38639 B15360.13;39912 B15360.39;\
    40486 B15360.14;38644 B15360.40;44100 B15360.15;44364 B15360.41;44494 B15360.16;31732 B15360.4\
    2;38998 B15360.21;45121 B15360.72;45216 B15360.22;33714 B15360.44;39662 B15360.23;45240 B15360\
    .45;45388 B15360.24;39894 B15360.46;44371 B15360.29;45798 B15360.47;45850 B15360.30;40491 B153\
    60.48;44500 B15360.31;45874 B15360.49;46085 B15360.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13115 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-69939) 8388608, degreeTerms% "13115 1;1311\
    6 -1;23242 -1;31651 -1;43835 -1;44845 -1;23860 -1;32996 -1;44856 -1;44958 -1;31732 -2;3899\
    8 -2;45121 -2;45216 -2;33714 -2;39662 -2;45240 -2;45388 -2;39894 -1;44371 -1;45798 -1;4585\
    0 -1;40491 -1;44500 -1;45874 -1;46085 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13116 B15360.33;23242 B15360.82;31651 B15360.17;43835 B15360.83;44845 B15360.18;23860 B15360.8\
    0;32996 B15360.19;44856 B15360.61;44958 B15360.20;31732 B15360.42;38998 B15360.21;45121 B15360\
    .72;45216 B15360.22;33714 B15360.44;39662 B15360.23;45240 B15360.45;45388 B15360.24;31732 B153\
    60.81;38998 B15360.25;45121 B15360.78;45216 B15360.26;33714 B15360.56;39662 B15360.27;45240 B1\
    5360.57;45388 B15360.28;39894 B15360.46;44371 B15360.29;45798 B15360.47;45850 B15360.30;40491 \
    B15360.48;44500 B15360.31;45874 B15360.49;46085 B15360.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13121 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-526419) 67108864, degreeTerms% "13121 1;13126 -\
    1;22418 -1;23858 -1;25472 -1;32993 -1;28742 -2;33709 -2;35237 -2;39659 -2;38640 -1;40487 -1;44\
    101 -1;44497 -1;31658 -1;44844 -1;32999 -1;44955 -1;39003 -2;45213 -2;39667 -2;45385 -2;44375 \
    -1;45852 -1;44504 -1;46086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13126 B15360.33;22418 B15360.1;23858 B15360.2;25472 B15360.3;32993 B15360.4;28742 B15360.5;337\
    09 B15360.6;35237 B15360.7;39659 B15360.8;28742 B15360.9;33709 B15360.10;35237 B15360.11;3965\
    9 B15360.12;38640 B15360.13;40487 B15360.14;44101 B15360.15;44497 B15360.16;31658 B15360.17;44\
    844 B15360.18;32999 B15360.19;44955 B15360.20;39003 B15360.21;45213 B15360.22;39667 B15360.23;\
    45385 B15360.24;39003 B15360.25;45213 B15360.26;39667 B15360.27;45385 B15360.28;44375 B15360.2\
    9;45852 B15360.30;44504 B15360.31;46086 B15360.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13121 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (266211) 67108864, degreeTerms% "13121 1;1312\
    5 -1;23275 -1;23858 -1;31696 -1;32993 -1;31763 -2;33709 -2;38995 -2;39659 -2;39931 -1;4048\
    7 -1;44368 -1;44497 -1;43847 -1;44844 -1;44855 -1;44955 -1;45119 -2;45213 -2;45237 -2;4538\
    5 -2;45799 -1;45852 -1;45876 -1;46086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13125 B15360.33;23275 B15360.58;23858 B15360.2;31696 B15360.59;32993 B15360.4;31763 B15360.35;\
    33709 B15360.6;38995 B15360.37;39659 B15360.8;31763 B15360.70;33709 B15360.10;38995 B15360.53;\
    39659 B15360.12;39931 B15360.39;40487 B15360.14;44368 B15360.41;44497 B15360.16;43847 B15360.8\
    3;44844 B15360.18;44855 B15360.61;44955 B15360.20;45119 B15360.72;45213 B15360.22;45237 B15360\
    .45;45385 B15360.24;45119 B15360.78;45213 B15360.26;45237 B15360.57;45385 B15360.28;45799 B153\
    60.47;45852 B15360.30;45876 B15360.49;46086 B15360.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13121 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-27051) 33554432, degreeTerms% "13121 1;1312\
    4 -1;22427 -1;25472 -1;31696 -1;32993 -1;28762 -2;35237 -2;38995 -2;39659 -2;38645 -1;4410\
    1 -1;44368 -1;44497 -1;23862 -1;32999 -1;44855 -1;44955 -1;33716 -2;39667 -2;45237 -2;4538\
    5 -2;40492 -1;44504 -1;45876 -1;46086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13124 B15360.33;22427 B15360.79;25472 B15360.3;31696 B15360.59;32993 B15360.4;28762 B15360.36;\
    35237 B15360.7;38995 B15360.37;39659 B15360.8;28762 B15360.52;35237 B15360.11;38995 B15360.53;\
    39659 B15360.12;38645 B15360.40;44101 B15360.15;44368 B15360.41;44497 B15360.16;23862 B15360.8\
    0;32999 B15360.19;44855 B15360.61;44955 B15360.20;33716 B15360.44;39667 B15360.23;45237 B15360\
    .45;45385 B15360.24;33716 B15360.56;39667 B15360.27;45237 B15360.57;45385 B15360.28;40492 B153\
    60.48;44504 B15360.31;45876 B15360.49;46086 B15360.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13121 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (30525) 16777216, degreeTerms% "13121 1;1312\
    3 -1;26040 -1;28742 -1;31763 -1;33709 -1;28762 -1;35237 -1;38995 -1;39659 -1;37013 -1;3864\
    0 -1;39931 -1;40487 -1;38645 -1;44101 -1;44368 -1;44497 -1;31735 -1;39003 -1;45119 -1;4521\
    3 -1;33716 -1;39667 -1;45237 -1;45385 -1;39898 -1;44375 -1;45799 -1;45852 -1;40492 -1;4450\
    4 -1;45876 -1;46086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13123 B15360.85;26040 B15360.34;28742 B15360.5;31763 B15360.35;33709 B15360.6;28762 B15360.36;\
    35237 B15360.7;38995 B15360.37;39659 B15360.8;37013 B15360.38;38640 B15360.13;39931 B15360.39;\
    40487 B15360.14;38645 B15360.40;44101 B15360.15;44368 B15360.41;44497 B15360.16;31735 B15360.4\
    2;39003 B15360.21;45119 B15360.72;45213 B15360.22;33716 B15360.44;39667 B15360.23;45237 B15360\
    .45;45385 B15360.24;39898 B15360.46;44375 B15360.29;45799 B15360.47;45852 B15360.30;40492 B153\
    60.48;44504 B15360.31;45876 B15360.49;46086 B15360.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (30525) 16777216, degreeTerms% "13121 1;1312\
    3 -1;26040 -1;28742 -1;31763 -1;33709 -1;28762 -1;35237 -1;38995 -1;39659 -1;37013 -1;3864\
    0 -1;39931 -1;40487 -1;38645 -1;44101 -1;44368 -1;44497 -1;31735 -1;39003 -1;45119 -1;4521\
    3 -1;33716 -1;39667 -1;45237 -1;45385 -1;39898 -1;44375 -1;45799 -1;45852 -1;40492 -1;4450\
    4 -1;45876 -1;46086 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13121 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1072569) 67108864, degreeTerms% "13121 1;13122 -\
    1;23248 -1;31658 -1;43847 -1;44844 -1;23862 -1;32999 -1;44855 -1;44955 -1;31735 -2;39003 -2;45\
    119 -2;45213 -2;33716 -2;39667 -2;45237 -2;45385 -2;39898 -1;44375 -1;45799 -1;45852 -1;40492 \
    -1;44504 -1;45876 -1;46086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13122 B15360.33;23248 B15360.82;31658 B15360.17;43847 B15360.83;44844 B15360.18;23862 B15360.8\
    0;32999 B15360.19;44855 B15360.61;44955 B15360.20;31735 B15360.42;39003 B15360.21;45119 B15360\
    .72;45213 B15360.22;33716 B15360.44;39667 B15360.23;45237 B15360.45;45385 B15360.24;31735 B153\
    60.81;39003 B15360.25;45119 B15360.78;45213 B15360.26;33716 B15360.56;39667 B15360.27;45237 B1\
    5360.57;45385 B15360.28;39898 B15360.46;44375 B15360.29;45799 B15360.47;45852 B15360.30;40492 \
    B15360.48;44504 B15360.31;45876 B15360.49;46086 B15360.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13127 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-639435) 67108864, degreeTerms% "13127 1;13130 -\
    1;22428 -1;23863 -1;25477 -1;33005 -2;28772 -2;33725 -2;35249 -2;39675 -4;38648 -1;40495 -1;44\
    102 -1;44505 -2;31659 -1;44861 -1;44965 -1;39011 -2;45261 -2;45406 -2;44382 -1;45877 -1;46087 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13130 B15360.0;22428 B15360.1;23863 B15360.2;25477 B15360.3;33005 B15360.4;28772 B15360.5;3372\
    5 B15360.6;35249 B15360.7;39675 B15360.8;28772 B15360.9;33725 B15360.10;35249 B15360.11;39675 \
    B15360.12;38648 B15360.13;40495 B15360.14;44102 B15360.15;44505 B15360.16;31659 B15360.17;4486\
    1 B15360.18;33005 B15360.19;44965 B15360.20;39011 B15360.21;45261 B15360.22;39675 B15360.23;45\
    406 B15360.24;39011 B15360.25;45261 B15360.26;39675 B15360.27;45406 B15360.28;44382 B15360.29;\
    45877 B15360.30;44505 B15360.31;46087 B15360.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13127 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-636647) 67108864, degreeTerms% "13127 1;13128 -\
    1;23249 -1;23863 -1;31659 -1;33005 -1;31738 -2;33725 -2;39011 -2;39675 -2;39909 -1;40495 -1;44\
    382 -1;44505 -1;43834 -1;44861 -2;44965 -1;45126 -2;45261 -4;45406 -2;45809 -1;45877 -2;46087 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13128 B15360.0;23249 B15360.58;23863 B15360.2;31659 B15360.59;33005 B15360.4;31738 B15360\
      .35;33725 B15360.6;39011 B15360.37;39675 B15360.8;31738 B15360.70;33725 B15360.10;39011 \
      B15360.53;39675 B15360.12;39909 B15360.39;40495 B15360.14;44382 B15360.41;44505 B15360.1\
      6;43834 B15360.60;44861 B15360.18;44861 B15360.61;44965 B15360.20;45126 B15360.43;45261 \
      B15360.22;45261 B15360.45;45406 B15360.24;45126 B15360.87;45261 B15360.26;45261 B15360.5\
      7;45406 B15360.28;45809 B15360.47;45877 B15360.30;45877 B15360.49;46087 B15360.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13127 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-639435) 67108864, degreeTerms% "13127 1;13130 \
    -1;22428 -1;25477 -1;31659 -1;33005 -2;28772 -2;35249 -2;39011 -2;39675 -4;38648 -1;44102 -1;4\
    4382 -1;44505 -2;23863 -1;44861 -1;44965 -1;33725 -2;45261 -2;45406 -2;40495 -1;45877 -1;4608\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13130 B15360.0;22428 B15360.1;23863 B15360.2;25477 B15360.3;33005 B15360.4;28772 B15360.5;3372\
    5 B15360.6;35249 B15360.7;39675 B15360.8;28772 B15360.9;33725 B15360.10;35249 B15360.11;39675 \
    B15360.12;38648 B15360.13;40495 B15360.14;44102 B15360.15;44505 B15360.16;31659 B15360.17;4486\
    1 B15360.18;33005 B15360.19;44965 B15360.20;39011 B15360.21;45261 B15360.22;39675 B15360.23;45\
    406 B15360.24;39011 B15360.25;45261 B15360.26;39675 B15360.27;45406 B15360.28;44382 B15360.29;\
    45877 B15360.30;44505 B15360.31;46087 B15360.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13127 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-119095) 16777216, degreeTerms% "13127 1;13129 \
    -1;26060 -1;28772 -2;31738 -2;33725 -2;35249 -1;39011 -2;39675 -2;37036 -1;38648 -2;39909 -2;4\
    0495 -2;44102 -1;44382 -2;44505 -2;45126 -1;45261 -2;45406 -1;45809 -1;45877 -2;46087 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13129 B15360.85;26060 B15360.34;28772 B15360.5;31738 B15360.35;33725 B15360.6;28772 B15360.36;\
    35249 B15360.7;39011 B15360.37;39675 B15360.8;37036 B15360.38;38648 B15360.13;39909 B15360.39;\
    40495 B15360.14;38648 B15360.40;44102 B15360.15;44382 B15360.41;44505 B15360.16;31738 B15360.4\
    2;39011 B15360.21;45126 B15360.43;45261 B15360.22;33725 B15360.44;39675 B15360.23;45261 B15360\
    .45;45406 B15360.24;39909 B15360.46;44382 B15360.29;45809 B15360.47;45877 B15360.30;40495 B153\
    60.48;44505 B15360.31;45877 B15360.49;46087 B15360.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-119095) 16777216, degreeTerms% "13127 1;13129 \
    -1;26060 -1;28772 -2;31738 -2;33725 -2;35249 -1;39011 -2;39675 -2;37036 -1;38648 -2;39909 -2;4\
    0495 -2;44102 -1;44382 -2;44505 -2;45126 -1;45261 -2;45406 -1;45809 -1;45877 -2;46087 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13127 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-636647) 67108864, degreeTerms% "13127 1;13128 \
    -1;23249 -1;31659 -1;43834 -1;44861 -2;23863 -1;33005 -1;44965 -1;31738 -2;39011 -2;45126 -2;4\
    5261 -4;33725 -2;39675 -2;45406 -2;39909 -1;44382 -1;45809 -1;45877 -2;40495 -1;44505 -1;4608\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13128 B15360.0;23249 B15360.58;23863 B15360.2;31659 B15360.59;33005 B15360.4;31738 B15360\
      .35;33725 B15360.6;39011 B15360.37;39675 B15360.8;31738 B15360.70;33725 B15360.10;39011 \
      B15360.53;39675 B15360.12;39909 B15360.39;40495 B15360.14;44382 B15360.41;44505 B15360.1\
      6;43834 B15360.60;44861 B15360.18;44861 B15360.61;44965 B15360.20;45126 B15360.43;45261 \
      B15360.22;45261 B15360.45;45406 B15360.24;45126 B15360.87;45261 B15360.26;45261 B15360.5\
      7;45406 B15360.28;45809 B15360.47;45877 B15360.30;45877 B15360.49;46087 B15360.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13131 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-226497) 8388608, degreeTerms% "13131 1;13134 -\
    1;22430 -1;23866 -1;25478 -1;33008 -2;28763 -2;33727 -2;35248 -2;39680 -4;38649 -1;40496 -1;44\
    103 -1;44508 -2;31666 -1;44859 -1;44961 -1;39016 -2;45255 -2;45402 -2;44386 -1;45879 -1;46088 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13134 B15360.0;22430 B15360.1;23866 B15360.2;25478 B15360.3;33008 B15360.4;28763 B15360.5;3372\
    7 B15360.6;35248 B15360.7;39680 B15360.8;28763 B15360.9;33727 B15360.10;35248 B15360.11;39680 \
    B15360.12;38649 B15360.13;40496 B15360.14;44103 B15360.15;44508 B15360.16;31666 B15360.17;4485\
    9 B15360.18;33008 B15360.19;44961 B15360.20;39016 B15360.21;45255 B15360.22;39680 B15360.23;45\
    402 B15360.24;39016 B15360.25;45255 B15360.26;39680 B15360.27;45402 B15360.28;44386 B15360.29;\
    45879 B15360.30;44508 B15360.31;46088 B15360.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13131 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-520003) 67108864, degreeTerms% "13131 1;13132 \
    -1;23255 -1;23866 -1;31666 -1;33008 -1;31742 -2;33727 -2;39016 -2;39680 -2;39913 -1;40496 -1;4\
    4386 -1;44508 -1;43839 -1;44859 -2;44961 -1;45124 -2;45255 -4;45402 -2;45810 -1;45879 -2;4608\
    8 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13132 B15360.0;23255 B15360.58;23866 B15360.2;31666 B15360.59;33008 B15360.4;31742 B15360\
      .35;33727 B15360.6;39016 B15360.37;39680 B15360.8;31742 B15360.70;33727 B15360.10;39016 \
      B15360.53;39680 B15360.12;39913 B15360.39;40496 B15360.14;44386 B15360.41;44508 B15360.1\
      6;43839 B15360.60;44859 B15360.18;44859 B15360.61;44961 B15360.20;45124 B15360.43;45255 \
      B15360.22;45255 B15360.45;45402 B15360.24;45124 B15360.87;45255 B15360.26;45255 B15360.5\
      7;45402 B15360.28;45810 B15360.47;45879 B15360.30;45879 B15360.49;46088 B15360.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15408


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13131 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-226497) 8388608, degreeTerms% "13131 1;1313\
    4 -1;22430 -1;25478 -1;31666 -1;33008 -2;28763 -2;35248 -2;39016 -2;39680 -4;38649 -1;4410\
    3 -1;44386 -1;44508 -2;23866 -1;44859 -1;44961 -1;33727 -2;45255 -2;45402 -2;40496 -1;4587\
    9 -1;46088 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13134 B15360.0;22430 B15360.1;23866 B15360.2;25478 B15360.3;33008 B15360.4;28763 B15360.5;3372\
    7 B15360.6;35248 B15360.7;39680 B15360.8;28763 B15360.9;33727 B15360.10;35248 B15360.11;39680 \
    B15360.12;38649 B15360.13;40496 B15360.14;44103 B15360.15;44508 B15360.16;31666 B15360.17;4485\
    9 B15360.18;33008 B15360.19;44961 B15360.20;39016 B15360.21;45255 B15360.22;39680 B15360.23;45\
    402 B15360.24;39016 B15360.25;45255 B15360.26;39680 B15360.27;45402 B15360.28;44386 B15360.29;\
    45879 B15360.30;44508 B15360.31;46088 B15360.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13131 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-481713) 33554432, degreeTerms% "13131 1;13133 -\
    1;26042 -1;28763 -2;31742 -2;33727 -2;35248 -1;39016 -2;39680 -2;37014 -1;38649 -2;39913 -2;40\
    496 -2;44103 -1;44386 -2;44508 -2;45124 -1;45255 -2;45402 -1;45810 -1;45879 -2;46088 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13133 B15360.85;26042 B15360.34;28763 B15360.5;31742 B15360.35;33727 B15360.6;28763 B15360.36;\
    35248 B15360.7;39016 B15360.37;39680 B15360.8;37014 B15360.38;38649 B15360.13;39913 B15360.39;\
    40496 B15360.14;38649 B15360.40;44103 B15360.15;44386 B15360.41;44508 B15360.16;31742 B15360.4\
    2;39016 B15360.21;45124 B15360.43;45255 B15360.22;33727 B15360.44;39680 B15360.23;45255 B15360\
    .45;45402 B15360.24;39913 B15360.46;44386 B15360.29;45810 B15360.47;45879 B15360.30;40496 B153\
    60.48;44508 B15360.31;45879 B15360.49;46088 B15360.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-481713) 33554432, degreeTerms% "13131 1;13133 -\
    1;26042 -1;28763 -2;31742 -2;33727 -2;35248 -1;39016 -2;39680 -2;37014 -1;38649 -2;39913 -2;40\
    496 -2;44103 -1;44386 -2;44508 -2;45124 -1;45255 -2;45402 -1;45810 -1;45879 -2;46088 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13131 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-520003) 67108864, degreeTerms% "13131 1;13132 -\
    1;23255 -1;31666 -1;43839 -1;44859 -2;23866 -1;33008 -1;44961 -1;31742 -2;39016 -2;45124 -2;45\
    255 -4;33727 -2;39680 -2;45402 -2;39913 -1;44386 -1;45810 -1;45879 -2;40496 -1;44508 -1;46088 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13132 B15360.0;23255 B15360.58;23866 B15360.2;31666 B15360.59;33008 B15360.4;31742 B15360\
      .35;33727 B15360.6;39016 B15360.37;39680 B15360.8;31742 B15360.70;33727 B15360.10;39016 \
      B15360.53;39680 B15360.12;39913 B15360.39;40496 B15360.14;44386 B15360.41;44508 B15360.1\
      6;43839 B15360.60;44859 B15360.18;44859 B15360.61;44961 B15360.20;45124 B15360.43;45255 \
      B15360.22;45255 B15360.45;45402 B15360.24;45124 B15360.87;45255 B15360.26;45255 B15360.5\
      7;45402 B15360.28;45810 B15360.47;45879 B15360.30;45879 B15360.49;46088 B15360.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13135 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1369) 67108864, degreeTerms% "13135 1;13138 -1;2\
    2434 -1;23870 -1;25479 -1;33015 -2;28760 -2;33734 -2;35246 -2;39695 -4;38652 -1;40498 -1;4410\
    4 -1;44517 -2;31697 -1;44858 -1;44959 -1;39031 -2;45252 -2;45400 -2;44399 -1;45883 -1;46089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13138 B15360.0;22434 B15360.1;23870 B15360.2;25479 B15360.3;33015 B15360.4;28760 B15360.5;3373\
    4 B15360.6;35246 B15360.7;39695 B15360.8;28760 B15360.9;33734 B15360.10;35246 B15360.11;39695 \
    B15360.12;38652 B15360.13;40498 B15360.14;44104 B15360.15;44517 B15360.16;31697 B15360.17;4485\
    8 B15360.18;33015 B15360.19;44959 B15360.20;39031 B15360.21;45252 B15360.22;39695 B15360.23;45\
    400 B15360.24;39031 B15360.25;45252 B15360.26;39695 B15360.27;45400 B15360.28;44399 B15360.29;\
    45883 B15360.30;44517 B15360.31;46089 B15360.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13135 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-191885) 33554432, degreeTerms% "13135 1;13136 -\
    1;23279 -1;23870 -1;31697 -1;33015 -1;31760 -2;33734 -2;39031 -2;39695 -2;39934 -1;40498 -1;44\
    399 -1;44517 -1;43862 -1;44858 -2;44959 -1;45122 -2;45252 -4;45400 -2;45811 -1;45883 -2;46089 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13136 B15360.0;23279 B15360.58;23870 B15360.2;31697 B15360.59;33015 B15360.4;31760 B15360\
      .35;33734 B15360.6;39031 B15360.37;39695 B15360.8;31760 B15360.70;33734 B15360.10;39031 \
      B15360.53;39695 B15360.12;39934 B15360.39;40498 B15360.14;44399 B15360.41;44517 B15360.1\
      6;43862 B15360.60;44858 B15360.18;44858 B15360.61;44959 B15360.20;45122 B15360.43;45252 \
      B15360.22;45252 B15360.45;45400 B15360.24;45122 B15360.87;45252 B15360.26;45252 B15360.5\
      7;45400 B15360.28;45811 B15360.47;45883 B15360.30;45883 B15360.49;46089 B15360.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13135 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1369) 67108864, degreeTerms% "13135 1;13138 -1;2\
    2434 -1;25479 -1;31697 -1;33015 -2;28760 -2;35246 -2;39031 -2;39695 -4;38652 -1;44104 -1;4439\
    9 -1;44517 -2;23870 -1;44858 -1;44959 -1;33734 -2;45252 -2;45400 -2;40498 -1;45883 -1;46089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13138 B15360.0;22434 B15360.1;23870 B15360.2;25479 B15360.3;33015 B15360.4;28760 B15360.5;3373\
    4 B15360.6;35246 B15360.7;39695 B15360.8;28760 B15360.9;33734 B15360.10;35246 B15360.11;39695 \
    B15360.12;38652 B15360.13;40498 B15360.14;44104 B15360.15;44517 B15360.16;31697 B15360.17;4485\
    8 B15360.18;33015 B15360.19;44959 B15360.20;39031 B15360.21;45252 B15360.22;39695 B15360.23;45\
    400 B15360.24;39031 B15360.25;45252 B15360.26;39695 B15360.27;45400 B15360.28;44399 B15360.29;\
    45883 B15360.30;44517 B15360.31;46089 B15360.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13135 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-54677) 67108864, degreeTerms% "13135 1;1313\
    7 -1;26037 -1;28760 -2;31760 -2;33734 -2;35246 -1;39031 -2;39695 -2;37009 -1;38652 -2;3993\
    4 -2;40498 -2;44104 -1;44399 -2;44517 -2;45122 -1;45252 -2;45400 -1;45811 -1;45883 -2;4608\
    9 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13137 B15360.85;26037 B15360.34;28760 B15360.5;31760 B15360.35;33734 B15360.6;28760 B15360.36;\
    35246 B15360.7;39031 B15360.37;39695 B15360.8;37009 B15360.38;38652 B15360.13;39934 B15360.39;\
    40498 B15360.14;38652 B15360.40;44104 B15360.15;44399 B15360.41;44517 B15360.16;31760 B15360.4\
    2;39031 B15360.21;45122 B15360.43;45252 B15360.22;33734 B15360.44;39695 B15360.23;45252 B15360\
    .45;45400 B15360.24;39934 B15360.46;44399 B15360.29;45811 B15360.47;45883 B15360.30;40498 B153\
    60.48;44517 B15360.31;45883 B15360.49;46089 B15360.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-54677) 67108864, degreeTerms% "13135 1;1313\
    7 -1;26037 -1;28760 -2;31760 -2;33734 -2;35246 -1;39031 -2;39695 -2;37009 -1;38652 -2;3993\
    4 -2;40498 -2;44104 -1;44399 -2;44517 -2;45122 -1;45252 -2;45400 -1;45811 -1;45883 -2;4608\
    9 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13135 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-191885) 33554432, degreeTerms% "13135 1;13136 -\
    1;23279 -1;31697 -1;43862 -1;44858 -2;23870 -1;33015 -1;44959 -1;31760 -2;39031 -2;45122 -2;45\
    252 -4;33734 -2;39695 -2;45400 -2;39934 -1;44399 -1;45811 -1;45883 -2;40498 -1;44517 -1;46089 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13136 B15360.0;23279 B15360.58;23870 B15360.2;31697 B15360.59;33015 B15360.4;31760 B15360\
      .35;33734 B15360.6;39031 B15360.37;39695 B15360.8;31760 B15360.70;33734 B15360.10;39031 \
      B15360.53;39695 B15360.12;39934 B15360.39;40498 B15360.14;44399 B15360.41;44517 B15360.1\
      6;43862 B15360.60;44858 B15360.18;44858 B15360.61;44959 B15360.20;45122 B15360.43;45252 \
      B15360.22;45252 B15360.45;45400 B15360.24;45122 B15360.87;45252 B15360.26;45252 B15360.5\
      7;45400 B15360.28;45811 B15360.47;45883 B15360.30;45883 B15360.49;46089 B15360.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13139 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1255941) 67108864, degreeTerms% "13139 1;1\
    3144 -1;22435 -1;23871 -1;25538 -1;33016 -1;28853 -2;33740 -2;35413 -2;39696 -2;38661 -1;4\
    0504 -1;44106 -1;44518 -1;32495 -1;44865 -1;35558 -1;45030 -1;41090 -2;45262 -2;41778 -2;4\
    5576 -2;45697 -1;45968 -1;46052 -1;46149 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13144 B15360.88;22435 B15360.89;23871 B15360.90;25538 B15360.91;33016 B15360.92;28853 B15360.9\
    3;33740 B15360.94;35413 B15360.95;39696 B15360.96;28853 B15360.97;33740 B15360.98;35413 B15360\
    .99;39696 B15360.100;38661 B15360.101;40504 B15360.102;44106 B15360.103;44518 B15360.104;3249\
    5 B15360.105;44865 B15360.106;35558 B15360.107;45030 B15360.108;41090 B15360.109;45262 B15360.\
    110;41778 B15360.111;45576 B15360.112;41090 B15360.113;45262 B15360.114;41778 B15360.115;4557\
    6 B15360.116;45697 B15360.117;45968 B15360.118;46052 B15360.119;46149 B15360.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13139 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-17) 1024, degreeTerms% "13139 1;13143 -1;2\
    3280 -1;23871 -1;31698 -1;33016 -1;31769 -2;33740 -2;39032 -2;39696 -2;39943 -1;40504 -1;4\
    4400 -1;44518 -1;43873 -1;44865 -1;44945 -1;45030 -1;45196 -2;45262 -2;45483 -2;45576 -2;4\
    5884 -1;45968 -1;46090 -1;46149 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13143 B15360.88;23280 B15360.121;23871 B15360.90;31698 B15360.122;33016 B15360.92;31769 B\
      15360.123;33740 B15360.94;39032 B15360.124;39696 B15360.96;31769 B15360.125;33740 B15360\
      .98;39032 B15360.126;39696 B15360.100;39943 B15360.127;40504 B15360.102;44400 B15360.128\
      \x3b44518 B15360.104;43873 B15360.129;44865 B15360.106;44945 B15360.130;45030 B15360.108\
      \x3b45196 B15360.131;45262 B15360.110;45483 B15360.132;45576 B15360.112;45196 B15360.133\
      \x3b45262 B15360.114;45483 B15360.134;45576 B15360.116;45884 B15360.135;45968 B15360.118\
      \x3b46090 B15360.136;46149 B15360.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13139 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-343027) 16777216, degreeTerms% "13139 1;13142 \
    -1;24396 -1;25538 -1;31698 -1;33016 -1;32842 -2;35413 -2;39032 -2;39696 -2;43972 -1;44106 -1;4\
    4400 -1;44518 -1;33013 -1;35558 -1;44945 -1;45030 -1;41334 -2;41778 -2;45483 -2;45576 -2;4586\
    8 -1;46052 -1;46090 -1;46149 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13142 B15360.88;24396 B15360.137;25538 B15360.91;31698 B15360.122;33016 B15360.92;32842 B\
      15360.138;35413 B15360.95;39032 B15360.124;39696 B15360.96;32842 B15360.139;35413 B15360\
      .99;39032 B15360.126;39696 B15360.100;43972 B15360.140;44106 B15360.103;44400 B15360.128\
      \x3b44518 B15360.104;33013 B15360.141;35558 B15360.107;44945 B15360.130;45030 B15360.108\
      \x3b41334 B15360.142;41778 B15360.111;45483 B15360.132;45576 B15360.112;41334 B15360.143\
      \x3b41778 B15360.115;45483 B15360.134;45576 B15360.116;45868 B15360.144;46052 B15360.119\
      \x3b46090 B15360.136;46149 B15360.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13139 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-434445) 33554432, degreeTerms% "13139 1;13\
    141 -1;26811 -1;28853 -1;31769 -1;33740 -1;32842 -1;35413 -1;39032 -1;39696 -1;38182 -1;38\
    661 -1;39943 -1;40504 -1;43972 -1;44106 -1;44400 -1;44518 -1;39022 -1;41090 -1;45196 -1;45\
    262 -1;41334 -1;41778 -1;45483 -1;45576 -1;45655 -1;45697 -1;45884 -1;45968 -1;45868 -1;46\
    052 -1;46090 -1;46149 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13141 B15360.145;26811 B15360.146;28853 B15360.93;31769 B15360.123;33740 B15360.94;32842 B1536\
    0.138;35413 B15360.95;39032 B15360.124;39696 B15360.96;38182 B15360.147;38661 B15360.101;3994\
    3 B15360.127;40504 B15360.102;43972 B15360.140;44106 B15360.103;44400 B15360.128;44518 B15360.\
    104;39022 B15360.148;41090 B15360.109;45196 B15360.131;45262 B15360.110;41334 B15360.142;4177\
    8 B15360.111;45483 B15360.132;45576 B15360.112;45655 B15360.149;45697 B15360.117;45884 B15360.\
    135;45968 B15360.118;45868 B15360.144;46052 B15360.119;46090 B15360.136;46149 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-434445) 33554432, degreeTerms% "13139 1;13\
    141 -1;26811 -1;28853 -1;31769 -1;33740 -1;32842 -1;35413 -1;39032 -1;39696 -1;38182 -1;38\
    661 -1;39943 -1;40504 -1;43972 -1;44106 -1;44400 -1;44518 -1;39022 -1;41090 -1;45196 -1;45\
    262 -1;41334 -1;41778 -1;45483 -1;45576 -1;45655 -1;45697 -1;45884 -1;45968 -1;45868 -1;46\
    052 -1;46090 -1;46149 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13139 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1057763) 67108864, degreeTerms% "13139 1;1\
    3140 -1;30928 -1;32495 -1;43873 -1;44865 -1;33013 -1;35558 -1;44945 -1;45030 -1;39022 -2;4\
    1090 -2;45196 -2;45262 -2;41334 -2;41778 -2;45483 -2;45576 -2;45655 -1;45697 -1;45884 -1;4\
    5968 -1;45868 -1;46052 -1;46090 -1;46149 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13140 B15360.88;30928 B15360.150;32495 B15360.105;43873 B15360.129;44865 B15360.106;33013 B153\
    60.141;35558 B15360.107;44945 B15360.130;45030 B15360.108;39022 B15360.148;41090 B15360.109;45\
    196 B15360.131;45262 B15360.110;41334 B15360.142;41778 B15360.111;45483 B15360.132;45576 B1536\
    0.112;39022 B15360.151;41090 B15360.113;45196 B15360.133;45262 B15360.114;41334 B15360.143;417\
    78 B15360.115;45483 B15360.134;45576 B15360.116;45655 B15360.149;45697 B15360.117;45884 B15360\
    .135;45968 B15360.118;45868 B15360.144;46052 B15360.119;46090 B15360.136;46149 B15360.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15408
end
end

/- ENReplay.Batches.Degree.B0241 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15424


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13145 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (216193) 67108864, degreeTerms% "13145 1;1315\
    0 -1;22436 -1;23872 -1;25529 -1;33017 -1;28854 -2;33742 -2;35396 -2;39697 -2;38663 -1;4050\
    6 -1;44107 -1;44519 -1;32478 -1;44867 -1;35538 -1;45013 -1;41074 -2;45265 -2;41732 -2;4556\
    4 -2;45690 -1;45969 -1;46044 -1;46150 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13150 B15360.88;22436 B15360.89;23872 B15360.90;25529 B15360.91;33017 B15360.92;28854 B15360.9\
    3;33742 B15360.94;35396 B15360.95;39697 B15360.96;28854 B15360.97;33742 B15360.98;35396 B15360\
    .99;39697 B15360.100;38663 B15360.101;40506 B15360.102;44107 B15360.103;44519 B15360.104;3247\
    8 B15360.105;44867 B15360.106;35538 B15360.107;45013 B15360.108;41074 B15360.152;45265 B15360.\
    153;41732 B15360.111;45564 B15360.154;41074 B15360.155;45265 B15360.156;41732 B15360.115;4556\
    4 B15360.157;45690 B15360.158;45969 B15360.118;46044 B15360.159;46150 B15360.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13145 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-201689) 33554432, degreeTerms% "13145 1;13149 -\
    1;23284 -1;23872 -1;31702 -1;33017 -1;31774 -2;33742 -2;39033 -2;39697 -2;39948 -1;40506 -1;44\
    401 -1;44519 -1;43878 -1;44867 -1;44928 -1;45013 -1;45185 -2;45265 -2;45458 -2;45564 -2;45885 \
    -1;45969 -1;46091 -1;46150 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13149 B15360.88;23284 B15360.121;23872 B15360.90;31702 B15360.122;33017 B15360.92;31774 B\
      15360.123;33742 B15360.94;39033 B15360.124;39697 B15360.96;31774 B15360.125;33742 B15360\
      .98;39033 B15360.126;39697 B15360.100;39948 B15360.127;40506 B15360.102;44401 B15360.128\
      \x3b44519 B15360.104;43878 B15360.129;44867 B15360.106;44928 B15360.130;45013 B15360.108\
      \x3b45185 B15360.131;45265 B15360.153;45458 B15360.132;45564 B15360.154;45185 B15360.133\
      \x3b45265 B15360.156;45458 B15360.134;45564 B15360.157;45885 B15360.135;45969 B15360.118\
      \x3b46091 B15360.136;46150 B15360.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13145 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-23427) 8388608, degreeTerms% "13145 1;1314\
    8 -1;24368 -1;25529 -1;31702 -1;33017 -1;32793 -2;35396 -2;39033 -2;39697 -2;43973 -1;4410\
    7 -1;44401 -1;44519 -1;32966 -1;35538 -1;44928 -1;45013 -1;41271 -2;41732 -2;45458 -2;4556\
    4 -2;45818 -1;46044 -1;46091 -1;46150 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13148 B15360.88;24368 B15360.137;25529 B15360.91;31702 B15360.122;33017 B15360.92;32793 B\
      15360.138;35396 B15360.95;39033 B15360.124;39697 B15360.96;32793 B15360.139;35396 B15360\
      .99;39033 B15360.126;39697 B15360.100;43973 B15360.140;44107 B15360.103;44401 B15360.128\
      \x3b44519 B15360.104;32966 B15360.141;35538 B15360.107;44928 B15360.130;45013 B15360.108\
      \x3b41271 B15360.142;41732 B15360.111;45458 B15360.132;45564 B15360.154;41271 B15360.143\
      \x3b41732 B15360.115;45458 B15360.134;45564 B15360.157;45818 B15360.144;46044 B15360.159\
      \x3b46091 B15360.136;46150 B15360.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13145 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-416657) 67108864, degreeTerms% "13145 1;13147 -\
    1;26812 -1;28854 -1;31774 -1;33742 -1;32793 -1;35396 -1;39033 -1;39697 -1;38184 -1;38663 -1;39\
    948 -1;40506 -1;43973 -1;44107 -1;44401 -1;44519 -1;39018 -1;41074 -1;45185 -1;45265 -1;41271 \
    -1;41732 -1;45458 -1;45564 -1;45628 -1;45690 -1;45885 -1;45969 -1;45818 -1;46044 -1;46091 -1;4\
    6150 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13147 B15360.145;26812 B15360.146;28854 B15360.93;31774 B15360.123;33742 B15360.94;32793 B1536\
    0.138;35396 B15360.95;39033 B15360.124;39697 B15360.96;38184 B15360.147;38663 B15360.101;3994\
    8 B15360.127;40506 B15360.102;43973 B15360.140;44107 B15360.103;44401 B15360.128;44519 B15360.\
    104;39018 B15360.148;41074 B15360.152;45185 B15360.131;45265 B15360.153;41271 B15360.142;4173\
    2 B15360.111;45458 B15360.132;45564 B15360.154;45628 B15360.149;45690 B15360.158;45885 B15360.\
    135;45969 B15360.118;45818 B15360.144;46044 B15360.159;46091 B15360.136;46150 B15360.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-416657) 67108864, degreeTerms% "13145 1;13147 -\
    1;26812 -1;28854 -1;31774 -1;33742 -1;32793 -1;35396 -1;39033 -1;39697 -1;38184 -1;38663 -1;39\
    948 -1;40506 -1;43973 -1;44107 -1;44401 -1;44519 -1;39018 -1;41074 -1;45185 -1;45265 -1;41271 \
    -1;41732 -1;45458 -1;45564 -1;45628 -1;45690 -1;45885 -1;45969 -1;45818 -1;46044 -1;46091 -1;4\
    6150 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13145 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-682807) 33554432, degreeTerms% "13145 1;13146 -\
    1;30917 -1;32478 -1;43878 -1;44867 -1;32966 -1;35538 -1;44928 -1;45013 -1;39018 -2;41074 -2;45\
    185 -2;45265 -2;41271 -2;41732 -2;45458 -2;45564 -2;45628 -1;45690 -1;45885 -1;45969 -1;45818 \
    -1;46044 -1;46091 -1;46150 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13146 B15360.88;30917 B15360.150;32478 B15360.105;43878 B15360.129;44867 B15360.106;32966 B153\
    60.141;35538 B15360.107;44928 B15360.130;45013 B15360.108;39018 B15360.148;41074 B15360.152;45\
    185 B15360.131;45265 B15360.153;41271 B15360.142;41732 B15360.111;45458 B15360.132;45564 B1536\
    0.154;39018 B15360.151;41074 B15360.155;45185 B15360.133;45265 B15360.156;41271 B15360.143;417\
    32 B15360.115;45458 B15360.134;45564 B15360.157;45628 B15360.149;45690 B15360.158;45885 B15360\
    .135;45969 B15360.118;45818 B15360.144;46044 B15360.159;46091 B15360.136;46150 B15360.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13151 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1064383) 67108864, degreeTerms% "13151 1;13\
    157 -1;22437 -1;23873 -1;25539 -1;33018 -1;28842 -1;33741 -1;35405 -1;39698 -1;28855 -1;33\
    743 -1;35415 -1;39700 -1;38662 -1;40505 -1;44108 -1;44520 -1;32487 -1;44868 -1;35552 -1;45\
    021 -1;41073 -1;45264 -1;41745 -1;45577 -1;41092 -1;45266 -1;41779 -1;45578 -1;45698 -1;45\
    970 -1;46053 -1;46151 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13157 B15360.88;22437 B15360.89;23873 B15360.90;25539 B15360.91;33018 B15360.92;28842 B15360.9\
    3;33741 B15360.94;35405 B15360.95;39698 B15360.96;28855 B15360.97;33743 B15360.98;35415 B15360\
    .99;39700 B15360.100;38662 B15360.101;40505 B15360.102;44108 B15360.103;44520 B15360.104;3248\
    7 B15360.105;44868 B15360.106;35552 B15360.107;45021 B15360.108;41073 B15360.109;45264 B15360.\
    160;41745 B15360.111;45577 B15360.154;41092 B15360.113;45266 B15360.114;41779 B15360.115;4557\
    8 B15360.116;45698 B15360.117;45970 B15360.118;46053 B15360.119;46151 B15360.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13151 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1236449) 67108864, degreeTerms% "13151 1;13\
    156 -1;23285 -1;23873 -1;31703 -1;33018 -1;31773 -1;33741 -1;39034 -1;39698 -1;31775 -1;33\
    743 -1;39035 -1;39700 -1;39947 -1;40505 -1;44402 -1;44520 -1;43879 -1;44868 -1;44934 -1;45\
    021 -1;45173 -1;45264 -1;45471 -1;45577 -1;45198 -1;45266 -1;45485 -1;45578 -1;45886 -1;45\
    970 -1;46092 -1;46151 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13156 B15360.88;23285 B15360.121;23873 B15360.90;31703 B15360.122;33018 B15360.92;31773 B\
      15360.123;33741 B15360.94;39034 B15360.124;39698 B15360.96;31775 B15360.125;33743 B15360\
      .98;39035 B15360.126;39700 B15360.100;39947 B15360.127;40505 B15360.102;44402 B15360.128\
      \x3b44520 B15360.104;43879 B15360.129;44868 B15360.106;44934 B15360.130;45021 B15360.108\
      \x3b45173 B15360.131;45264 B15360.160;45471 B15360.132;45577 B15360.154;45198 B15360.133\
      \x3b45266 B15360.114;45485 B15360.134;45578 B15360.116;45886 B15360.135;45970 B15360.118\
      \x3b46092 B15360.136;46151 B15360.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13151 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1055195) 67108864, degreeTerms% "13151 1;13\
    155 -1;24397 -1;25539 -1;31703 -1;33018 -1;32827 -1;35405 -1;39034 -1;39698 -1;32844 -1;35\
    415 -1;39035 -1;39700 -1;43974 -1;44108 -1;44402 -1;44520 -1;33011 -1;35552 -1;44934 -1;45\
    021 -1;41321 -1;41745 -1;45471 -1;45577 -1;41335 -1;41779 -1;45485 -1;45578 -1;45862 -1;46\
    053 -1;46092 -1;46151 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13155 B15360.88;24397 B15360.137;25539 B15360.91;31703 B15360.122;33018 B15360.92;32827 B\
      15360.138;35405 B15360.95;39034 B15360.124;39698 B15360.96;32844 B15360.139;35415 B15360\
      .99;39035 B15360.126;39700 B15360.100;43974 B15360.140;44108 B15360.103;44402 B15360.128\
      \x3b44520 B15360.104;33011 B15360.141;35552 B15360.107;44934 B15360.130;45021 B15360.108\
      \x3b41321 B15360.142;41745 B15360.111;45471 B15360.132;45577 B15360.154;41335 B15360.143\
      \x3b41779 B15360.115;45485 B15360.134;45578 B15360.116;45862 B15360.144;46053 B15360.119\
      \x3b46092 B15360.136;46151 B15360.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13151 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-617465) 33554432, degreeTerms% "13151 1;13154 -\
    1;26777 -1;28842 -1;31773 -1;33741 -1;32827 -1;35405 -1;39034 -1;39698 -1;38183 -1;38662 -1;39\
    947 -1;40505 -1;43974 -1;44108 -1;44402 -1;44520 -1;38962 -1;41073 -1;45173 -1;45264 -1;41321 \
    -1;41745 -1;45471 -1;45577 -1;45646 -1;45698 -1;45886 -1;45970 -1;45862 -1;46053 -1;46092 -1;4\
    6151 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13154 B15360.88;26777 B15360.146;28842 B15360.93;31773 B15360.123;33741 B15360.94;32827 B\
      15360.138;35405 B15360.95;39034 B15360.124;39698 B15360.96;38183 B15360.147;38662 B15360\
      .101;39947 B15360.127;40505 B15360.102;43974 B15360.140;44108 B15360.103;44402 B15360.12\
      8;44520 B15360.104;38962 B15360.148;41073 B15360.109;45173 B15360.131;45264 B15360.160;4\
      1321 B15360.142;41745 B15360.111;45471 B15360.132;45577 B15360.154;45646 B15360.149;4569\
      8 B15360.117;45886 B15360.135;45970 B15360.118;45862 B15360.144;46053 B15360.119;46092 B\
      15360.136;46151 B15360.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13151 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1235865) 67108864, degreeTerms% "13151 1;1\
    3153 -1;26813 -1;28855 -1;31775 -1;33743 -1;32844 -1;35415 -1;39035 -1;39700 -1;38183 -1;3\
    8662 -1;39947 -1;40505 -1;43974 -1;44108 -1;44402 -1;44520 -1;39023 -1;41092 -1;45198 -1;4\
    5266 -1;41335 -1;41779 -1;45485 -1;45578 -1;45646 -1;45698 -1;45886 -1;45970 -1;45862 -1;4\
    6053 -1;46092 -1;46151 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13153 B15360.88;26813 B15360.161;28855 B15360.97;31775 B15360.125;33743 B15360.98;32844 B15360\
    .139;35415 B15360.99;39035 B15360.126;39700 B15360.100;38183 B15360.147;38662 B15360.101;3994\
    7 B15360.127;40505 B15360.102;43974 B15360.140;44108 B15360.103;44402 B15360.128;44520 B15360.\
    104;39023 B15360.151;41092 B15360.113;45198 B15360.133;45266 B15360.114;41335 B15360.143;4177\
    9 B15360.115;45485 B15360.134;45578 B15360.116;45646 B15360.149;45698 B15360.117;45886 B15360.\
    135;45970 B15360.118;45862 B15360.144;46053 B15360.119;46092 B15360.136;46151 B15360.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13151 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1089181) 67108864, degreeTerms% "13151 1;1\
    3152 -1;30923 -1;32487 -1;43879 -1;44868 -1;33011 -1;35552 -1;44934 -1;45021 -1;38962 -1;4\
    1073 -1;45173 -1;45264 -1;41321 -1;41745 -1;45471 -1;45577 -1;39023 -1;41092 -1;45198 -1;4\
    5266 -1;41335 -1;41779 -1;45485 -1;45578 -1;45646 -1;45698 -1;45886 -1;45970 -1;45862 -1;4\
    6053 -1;46092 -1;46151 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13152 B15360.88;30923 B15360.150;32487 B15360.105;43879 B15360.129;44868 B15360.106;33011 B153\
    60.141;35552 B15360.107;44934 B15360.130;45021 B15360.108;38962 B15360.148;41073 B15360.109;45\
    173 B15360.131;45264 B15360.160;41321 B15360.142;41745 B15360.111;45471 B15360.132;45577 B1536\
    0.154;39023 B15360.151;41092 B15360.113;45198 B15360.133;45266 B15360.114;41335 B15360.143;417\
    79 B15360.115;45485 B15360.134;45578 B15360.116;45646 B15360.149;45698 B15360.117;45886 B15360\
    .135;45970 B15360.118;45862 B15360.144;46053 B15360.119;46092 B15360.136;46151 B15360.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13158 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1510983) 67108864, degreeTerms% "13158 1;1\
    3163 -1;22438 -1;23874 -1;25540 -1;33020 -1;28856 -2;33745 -2;35414 -2;39701 -2;38665 -1;4\
    0507 -1;44109 -1;44521 -1;32469 -1;44866 -1;35545 -1;45032 -1;41084 -2;45267 -2;41757 -2;4\
    5579 -2;45699 -1;45971 -1;46054 -1;46152 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13163 B15360.88;22438 B15360.89;23874 B15360.90;25540 B15360.91;33020 B15360.92;28856 B15360.9\
    3;33745 B15360.94;35414 B15360.95;39701 B15360.96;28856 B15360.97;33745 B15360.98;35414 B15360\
    .99;39701 B15360.100;38665 B15360.101;40507 B15360.102;44109 B15360.103;44521 B15360.104;3246\
    9 B15360.105;44866 B15360.106;35545 B15360.107;45032 B15360.108;41084 B15360.109;45267 B15360.\
    110;41757 B15360.111;45579 B15360.112;41084 B15360.113;45267 B15360.114;41757 B15360.115;4557\
    9 B15360.116;45699 B15360.158;45971 B15360.118;46054 B15360.159;46152 B15360.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13158 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1529333) 67108864, degreeTerms% "13158 1;1\
    3162 -1;23286 -1;23874 -1;31704 -1;33020 -1;31776 -2;33745 -2;39036 -2;39701 -2;39949 -1;4\
    0507 -1;44403 -1;44521 -1;43876 -1;44866 -1;44946 -1;45032 -1;45197 -2;45267 -2;45484 -2;4\
    5579 -2;45887 -1;45971 -1;46093 -1;46152 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13162 B15360.88;23286 B15360.121;23874 B15360.90;31704 B15360.122;33020 B15360.92;31776 B\
      15360.123;33745 B15360.94;39036 B15360.124;39701 B15360.96;31776 B15360.125;33745 B15360\
      .98;39036 B15360.126;39701 B15360.100;39949 B15360.127;40507 B15360.102;44403 B15360.128\
      \x3b44521 B15360.104;43876 B15360.129;44866 B15360.106;44946 B15360.130;45032 B15360.108\
      \x3b45197 B15360.131;45267 B15360.110;45484 B15360.132;45579 B15360.112;45197 B15360.133\
      \x3b45267 B15360.114;45484 B15360.134;45579 B15360.116;45887 B15360.135;45971 B15360.118\
      \x3b46093 B15360.136;46152 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13158 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1125757) 67108864, degreeTerms% "13158 1;1\
    3161 -1;24398 -1;25540 -1;31704 -1;33020 -1;32843 -2;35414 -2;39036 -2;39701 -2;43975 -1;4\
    4109 -1;44403 -1;44521 -1;32998 -1;35545 -1;44946 -1;45032 -1;41328 -2;41757 -2;45484 -2;4\
    5579 -2;45855 -1;46054 -1;46093 -1;46152 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13161 B15360.88;24398 B15360.137;25540 B15360.91;31704 B15360.122;33020 B15360.92;32843 B\
      15360.138;35414 B15360.95;39036 B15360.124;39701 B15360.96;32843 B15360.139;35414 B15360\
      .99;39036 B15360.126;39701 B15360.100;43975 B15360.140;44109 B15360.103;44403 B15360.128\
      \x3b44521 B15360.104;32998 B15360.141;35545 B15360.107;44946 B15360.130;45032 B15360.108\
      \x3b41328 B15360.142;41757 B15360.111;45484 B15360.132;45579 B15360.112;41328 B15360.143\
      \x3b41757 B15360.115;45484 B15360.134;45579 B15360.116;45855 B15360.144;46054 B15360.159\
      \x3b46093 B15360.136;46152 B15360.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13158 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-408571) 33554432, degreeTerms% "13158 1;13\
    160 -1;26814 -1;28856 -1;31776 -1;33745 -1;32843 -1;35414 -1;39036 -1;39701 -1;38185 -1;38\
    665 -1;39949 -1;40507 -1;43975 -1;44109 -1;44403 -1;44521 -1;39000 -1;41084 -1;45197 -1;45\
    267 -1;41328 -1;41757 -1;45484 -1;45579 -1;45637 -1;45699 -1;45887 -1;45971 -1;45855 -1;46\
    054 -1;46093 -1;46152 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13160 B15360.145;26814 B15360.146;28856 B15360.93;31776 B15360.123;33745 B15360.94;32843 B1536\
    0.138;35414 B15360.95;39036 B15360.124;39701 B15360.96;38185 B15360.147;38665 B15360.101;3994\
    9 B15360.127;40507 B15360.102;43975 B15360.140;44109 B15360.103;44403 B15360.128;44521 B15360.\
    104;39000 B15360.148;41084 B15360.109;45197 B15360.131;45267 B15360.110;41328 B15360.142;4175\
    7 B15360.111;45484 B15360.132;45579 B15360.112;45637 B15360.149;45699 B15360.158;45887 B15360.\
    135;45971 B15360.118;45855 B15360.144;46054 B15360.159;46093 B15360.136;46152 B15360.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15440


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13158 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-408571) 33554432, degreeTerms% "13158 1;13160 -\
    1;26814 -1;28856 -1;31776 -1;33745 -1;32843 -1;35414 -1;39036 -1;39701 -1;38185 -1;38665 -1;39\
    949 -1;40507 -1;43975 -1;44109 -1;44403 -1;44521 -1;39000 -1;41084 -1;45197 -1;45267 -1;41328 \
    -1;41757 -1;45484 -1;45579 -1;45637 -1;45699 -1;45887 -1;45971 -1;45855 -1;46054 -1;46093 -1;4\
    6152 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13160 B15360.145;26814 B15360.146;28856 B15360.93;31776 B15360.123;33745 B15360.94;32843 B1536\
    0.138;35414 B15360.95;39036 B15360.124;39701 B15360.96;38185 B15360.147;38665 B15360.101;3994\
    9 B15360.127;40507 B15360.102;43975 B15360.140;44109 B15360.103;44403 B15360.128;44521 B15360.\
    104;39000 B15360.148;41084 B15360.109;45197 B15360.131;45267 B15360.110;41328 B15360.142;4175\
    7 B15360.111;45484 B15360.132;45579 B15360.112;45637 B15360.149;45699 B15360.158;45887 B15360.\
    135;45971 B15360.118;45855 B15360.144;46054 B15360.159;46093 B15360.136;46152 B15360.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13158 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-990721) 67108864, degreeTerms% "13158 1;13159 -\
    1;30896 -1;32469 -1;43876 -1;44866 -1;32998 -1;35545 -1;44946 -1;45032 -1;39000 -2;41084 -2;45\
    197 -2;45267 -2;41328 -2;41757 -2;45484 -2;45579 -2;45637 -1;45699 -1;45887 -1;45971 -1;45855 \
    -1;46054 -1;46093 -1;46152 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13159 B15360.88;30896 B15360.150;32469 B15360.105;43876 B15360.129;44866 B15360.106;32998 B153\
    60.141;35545 B15360.107;44946 B15360.130;45032 B15360.108;39000 B15360.148;41084 B15360.109;45\
    197 B15360.131;45267 B15360.110;41328 B15360.142;41757 B15360.111;45484 B15360.132;45579 B1536\
    0.112;39000 B15360.151;41084 B15360.113;45197 B15360.133;45267 B15360.114;41328 B15360.143;417\
    57 B15360.115;45484 B15360.134;45579 B15360.116;45637 B15360.149;45699 B15360.158;45887 B15360\
    .135;45971 B15360.118;45855 B15360.144;46054 B15360.159;46093 B15360.136;46152 B15360.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13164 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-551547) 33554432, degreeTerms% "13164 1;13169 -\
    1;22440 -1;23875 -1;25542 -1;33021 -1;28861 -2;33746 -2;35417 -2;39702 -2;38666 -1;40508 -1;44\
    110 -1;44522 -1;32500 -1;44870 -1;35561 -1;45034 -1;41096 -2;45269 -2;41782 -2;45584 -2;45702 \
    -1;45975 -1;46058 -1;46157 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13169 B15360.88;22440 B15360.89;23875 B15360.90;25542 B15360.91;33021 B15360.92;28861 B15360.9\
    3;33746 B15360.94;35417 B15360.95;39702 B15360.96;28861 B15360.97;33746 B15360.98;35417 B15360\
    .99;39702 B15360.100;38666 B15360.101;40508 B15360.102;44110 B15360.103;44522 B15360.104;3250\
    0 B15360.105;44870 B15360.106;35561 B15360.107;45034 B15360.108;41096 B15360.109;45269 B15360.\
    110;41782 B15360.111;45584 B15360.112;41096 B15360.113;45269 B15360.114;41782 B15360.115;4558\
    4 B15360.116;45702 B15360.117;45975 B15360.118;46058 B15360.119;46157 B15360.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13164 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-197583) 8388608, degreeTerms% "13164 1;1316\
    8 -1;23281 -1;23875 -1;31699 -1;33021 -1;31770 -2;33746 -2;39037 -2;39702 -2;39944 -1;4050\
    8 -1;44404 -1;44522 -1;43874 -1;44870 -1;44947 -1;45034 -1;45202 -2;45269 -2;45488 -2;4558\
    4 -2;45891 -1;45975 -1;46098 -1;46157 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13168 B15360.88;23281 B15360.121;23875 B15360.90;31699 B15360.122;33021 B15360.92;31770 B\
      15360.123;33746 B15360.94;39037 B15360.124;39702 B15360.96;31770 B15360.125;33746 B15360\
      .98;39037 B15360.126;39702 B15360.100;39944 B15360.127;40508 B15360.102;44404 B15360.128\
      \x3b44522 B15360.104;43874 B15360.129;44870 B15360.106;44947 B15360.130;45034 B15360.108\
      \x3b45202 B15360.131;45269 B15360.110;45488 B15360.132;45584 B15360.112;45202 B15360.133\
      \x3b45269 B15360.114;45488 B15360.134;45584 B15360.116;45891 B15360.135;45975 B15360.118\
      \x3b46098 B15360.136;46157 B15360.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13164 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1288513) 67108864, degreeTerms% "13164 1;13167 \
    -1;24376 -1;25542 -1;31699 -1;33021 -1;32803 -2;35417 -2;39037 -2;39702 -2;43976 -1;44110 -1;4\
    4404 -1;44522 -1;32985 -1;35561 -1;44947 -1;45034 -1;41304 -2;41782 -2;45488 -2;45584 -2;4584\
    8 -1;46058 -1;46098 -1;46157 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13167 B15360.88;24376 B15360.137;25542 B15360.91;31699 B15360.122;33021 B15360.92;32803 B\
      15360.138;35417 B15360.95;39037 B15360.124;39702 B15360.96;32803 B15360.139;35417 B15360\
      .99;39037 B15360.126;39702 B15360.100;43976 B15360.140;44110 B15360.103;44404 B15360.128\
      \x3b44522 B15360.104;32985 B15360.141;35561 B15360.107;44947 B15360.130;45034 B15360.108\
      \x3b41304 B15360.142;41782 B15360.111;45488 B15360.132;45584 B15360.112;41304 B15360.143\
      \x3b41782 B15360.115;45488 B15360.134;45584 B15360.116;45848 B15360.144;46058 B15360.119\
      \x3b46098 B15360.136;46157 B15360.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13164 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-321795) 16777216, degreeTerms% "13164 1;13166 -\
    1;26815 -1;28861 -1;31770 -1;33746 -1;32803 -1;35417 -1;39037 -1;39702 -1;38186 -1;38666 -1;39\
    944 -1;40508 -1;43976 -1;44110 -1;44404 -1;44522 -1;39024 -1;41096 -1;45202 -1;45269 -1;41304 \
    -1;41782 -1;45488 -1;45584 -1;45657 -1;45702 -1;45891 -1;45975 -1;45848 -1;46058 -1;46098 -1;4\
    6157 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13166 B15360.145;26815 B15360.146;28861 B15360.93;31770 B15360.123;33746 B15360.94;32803 B1536\
    0.138;35417 B15360.95;39037 B15360.124;39702 B15360.96;38186 B15360.147;38666 B15360.101;3994\
    4 B15360.127;40508 B15360.102;43976 B15360.140;44110 B15360.103;44404 B15360.128;44522 B15360.\
    104;39024 B15360.148;41096 B15360.109;45202 B15360.131;45269 B15360.110;41304 B15360.142;4178\
    2 B15360.111;45488 B15360.132;45584 B15360.112;45657 B15360.149;45702 B15360.117;45891 B15360.\
    135;45975 B15360.118;45848 B15360.144;46058 B15360.119;46098 B15360.136;46157 B15360.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-321795) 16777216, degreeTerms% "13164 1;13166 -\
    1;26815 -1;28861 -1;31770 -1;33746 -1;32803 -1;35417 -1;39037 -1;39702 -1;38186 -1;38666 -1;39\
    944 -1;40508 -1;43976 -1;44110 -1;44404 -1;44522 -1;39024 -1;41096 -1;45202 -1;45269 -1;41304 \
    -1;41782 -1;45488 -1;45584 -1;45657 -1;45702 -1;45891 -1;45975 -1;45848 -1;46058 -1;46098 -1;4\
    6157 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13164 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-524197) 33554432, degreeTerms% "13164 1;13165 -\
    1;30930 -1;32500 -1;43874 -1;44870 -1;32985 -1;35561 -1;44947 -1;45034 -1;39024 -2;41096 -2;45\
    202 -2;45269 -2;41304 -2;41782 -2;45488 -2;45584 -2;45657 -1;45702 -1;45891 -1;45975 -1;45848 \
    -1;46058 -1;46098 -1;46157 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13165 B15360.88;30930 B15360.150;32500 B15360.105;43874 B15360.129;44870 B15360.106;32985 B153\
    60.141;35561 B15360.107;44947 B15360.130;45034 B15360.108;39024 B15360.148;41096 B15360.109;45\
    202 B15360.131;45269 B15360.110;41304 B15360.142;41782 B15360.111;45488 B15360.132;45584 B1536\
    0.112;39024 B15360.151;41096 B15360.113;45202 B15360.133;45269 B15360.114;41304 B15360.143;417\
    82 B15360.115;45488 B15360.134;45584 B15360.116;45657 B15360.149;45702 B15360.117;45891 B15360\
    .135;45975 B15360.118;45848 B15360.144;46058 B15360.119;46098 B15360.136;46157 B15360.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13170 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-15673) 2097152, degreeTerms% "13170 1;1317\
    5 -1;22441 -1;23876 -1;25545 -1;33023 -1;28862 -2;33748 -2;35420 -2;39704 -2;38667 -1;4050\
    9 -1;44111 -1;44523 -1;32497 -1;44869 -1;35563 -1;45038 -1;41098 -2;45270 -2;41787 -2;4558\
    5 -2;45703 -1;45976 -1;46059 -1;46158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13175 B15360.88;22441 B15360.89;23876 B15360.90;25545 B15360.91;33023 B15360.92;28862 B15360.9\
    3;33748 B15360.94;35420 B15360.95;39704 B15360.96;28862 B15360.97;33748 B15360.98;35420 B15360\
    .99;39704 B15360.100;38667 B15360.101;40509 B15360.102;44111 B15360.103;44523 B15360.104;3249\
    7 B15360.105;44869 B15360.106;35563 B15360.107;45038 B15360.108;41098 B15360.109;45270 B15360.\
    110;41787 B15360.111;45585 B15360.112;41098 B15360.113;45270 B15360.114;41787 B15360.115;4558\
    5 B15360.116;45703 B15360.117;45976 B15360.118;46059 B15360.119;46158 B15360.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13170 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-548605) 67108864, degreeTerms% "13170 1;13174 -\
    1;23282 -1;23876 -1;31701 -1;33023 -1;31772 -2;33748 -2;39039 -2;39704 -2;39946 -1;40509 -1;44\
    406 -1;44523 -1;43864 -1;44869 -1;44951 -1;45038 -1;45205 -2;45270 -2;45494 -2;45585 -2;45892 \
    -1;45976 -1;46099 -1;46158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13174 B15360.88;23282 B15360.121;23876 B15360.90;31701 B15360.122;33023 B15360.92;31772 B\
      15360.123;33748 B15360.94;39039 B15360.124;39704 B15360.96;31772 B15360.125;33748 B15360\
      .98;39039 B15360.126;39704 B15360.100;39946 B15360.127;40509 B15360.102;44406 B15360.128\
      \x3b44523 B15360.104;43864 B15360.129;44869 B15360.106;44951 B15360.130;45038 B15360.108\
      \x3b45205 B15360.131;45270 B15360.110;45494 B15360.132;45585 B15360.112;45205 B15360.133\
      \x3b45270 B15360.114;45494 B15360.134;45585 B15360.116;45892 B15360.135;45976 B15360.118\
      \x3b46099 B15360.136;46158 B15360.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13170 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-216705) 33554432, degreeTerms% "13170 1;13173 \
    -1;24399 -1;25545 -1;31701 -1;33023 -1;32845 -2;35420 -2;39039 -2;39704 -2;43977 -1;44111 -1;4\
    4406 -1;44523 -1;33003 -1;35563 -1;44951 -1;45038 -1;41339 -2;41787 -2;45494 -2;45585 -2;4587\
    0 -1;46059 -1;46099 -1;46158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13173 B15360.88;24399 B15360.137;25545 B15360.91;31701 B15360.122;33023 B15360.92;32845 B\
      15360.138;35420 B15360.95;39039 B15360.124;39704 B15360.96;32845 B15360.139;35420 B15360\
      .99;39039 B15360.126;39704 B15360.100;43977 B15360.140;44111 B15360.103;44406 B15360.128\
      \x3b44523 B15360.104;33003 B15360.141;35563 B15360.107;44951 B15360.130;45038 B15360.108\
      \x3b41339 B15360.142;41787 B15360.111;45494 B15360.132;45585 B15360.112;41339 B15360.143\
      \x3b41787 B15360.115;45494 B15360.134;45585 B15360.116;45870 B15360.144;46059 B15360.119\
      \x3b46099 B15360.136;46158 B15360.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13170 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-196799) 33554432, degreeTerms% "13170 1;13\
    172 -1;26816 -1;28862 -1;31772 -1;33748 -1;32845 -1;35420 -1;39039 -1;39704 -1;38187 -1;38\
    667 -1;39946 -1;40509 -1;43977 -1;44111 -1;44406 -1;44523 -1;39007 -1;41098 -1;45205 -1;45\
    270 -1;41339 -1;41787 -1;45494 -1;45585 -1;45659 -1;45703 -1;45892 -1;45976 -1;45870 -1;46\
    059 -1;46099 -1;46158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13172 B15360.145;26816 B15360.146;28862 B15360.93;31772 B15360.123;33748 B15360.94;32845 B1536\
    0.138;35420 B15360.95;39039 B15360.124;39704 B15360.96;38187 B15360.147;38667 B15360.101;3994\
    6 B15360.127;40509 B15360.102;43977 B15360.140;44111 B15360.103;44406 B15360.128;44523 B15360.\
    104;39007 B15360.148;41098 B15360.109;45205 B15360.131;45270 B15360.110;41339 B15360.142;4178\
    7 B15360.111;45494 B15360.132;45585 B15360.112;45659 B15360.149;45703 B15360.117;45892 B15360.\
    135;45976 B15360.118;45870 B15360.144;46059 B15360.119;46099 B15360.136;46158 B15360.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-196799) 33554432, degreeTerms% "13170 1;13\
    172 -1;26816 -1;28862 -1;31772 -1;33748 -1;32845 -1;35420 -1;39039 -1;39704 -1;38187 -1;38\
    667 -1;39946 -1;40509 -1;43977 -1;44111 -1;44406 -1;44523 -1;39007 -1;41098 -1;45205 -1;45\
    270 -1;41339 -1;41787 -1;45494 -1;45585 -1;45659 -1;45703 -1;45892 -1;45976 -1;45870 -1;46\
    059 -1;46099 -1;46158 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13170 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-287817) 33554432, degreeTerms% "13170 1;13171 \
    -1;30904 -1;32497 -1;43864 -1;44869 -1;33003 -1;35563 -1;44951 -1;45038 -1;39007 -2;41098 -2;4\
    5205 -2;45270 -2;41339 -2;41787 -2;45494 -2;45585 -2;45659 -1;45703 -1;45892 -1;45976 -1;4587\
    0 -1;46059 -1;46099 -1;46158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13171 B15360.88;30904 B15360.150;32497 B15360.105;43864 B15360.129;44869 B15360.106;33003 B153\
    60.141;35563 B15360.107;44951 B15360.130;45038 B15360.108;39007 B15360.148;41098 B15360.109;45\
    205 B15360.131;45270 B15360.110;41339 B15360.142;41787 B15360.111;45494 B15360.132;45585 B1536\
    0.112;39007 B15360.151;41098 B15360.113;45205 B15360.133;45270 B15360.114;41339 B15360.143;417\
    87 B15360.115;45494 B15360.134;45585 B15360.116;45659 B15360.149;45703 B15360.117;45892 B15360\
    .135;45976 B15360.118;45870 B15360.144;46059 B15360.119;46099 B15360.136;46158 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13176 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1785233) 67108864, degreeTerms% "13176 1;1\
    3182 -1;22442 -1;23877 -1;25543 -1;33024 -1;28858 -1;33749 -1;35416 -1;39705 -1;28863 -1;3\
    3752 -1;35418 -1;39707 -1;38669 -1;40511 -1;44112 -1;44525 -1;32499 -1;44872 -1;35560 -1;4\
    5033 -1;41093 -1;45273 -1;41780 -1;45586 -1;41097 -1;45275 -1;41783 -1;45587 -1;45704 -1;4\
    5977 -1;46060 -1;46159 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13182 B15360.88;22442 B15360.89;23877 B15360.90;25543 B15360.91;33024 B15360.92;28858 B15360.9\
    3;33749 B15360.94;35416 B15360.95;39705 B15360.96;28863 B15360.97;33752 B15360.98;35418 B15360\
    .99;39707 B15360.100;38669 B15360.101;40511 B15360.102;44112 B15360.103;44525 B15360.104;3249\
    9 B15360.105;44872 B15360.106;35560 B15360.107;45033 B15360.108;41093 B15360.109;45273 B15360.\
    110;41780 B15360.111;45586 B15360.112;41097 B15360.113;45275 B15360.114;41783 B15360.115;4558\
    7 B15360.116;45704 B15360.117;45977 B15360.118;46060 B15360.119;46159 B15360.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13176 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-989851) 67108864, degreeTerms% "13176 1;13\
    181 -1;23287 -1;23877 -1;31705 -1;33024 -1;31777 -1;33749 -1;39040 -1;39705 -1;31780 -1;33\
    752 -1;39042 -1;39707 -1;39951 -1;40511 -1;44408 -1;44525 -1;43880 -1;44872 -1;44938 -1;45\
    033 -1;45199 -1;45273 -1;45486 -1;45586 -1;45203 -1;45275 -1;45489 -1;45587 -1;45893 -1;45\
    977 -1;46100 -1;46159 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13181 B15360.88;23287 B15360.121;23877 B15360.90;31705 B15360.122;33024 B15360.92;31777 B\
      15360.123;33749 B15360.94;39040 B15360.124;39705 B15360.96;31780 B15360.125;33752 B15360\
      .98;39042 B15360.126;39707 B15360.100;39951 B15360.127;40511 B15360.102;44408 B15360.128\
      \x3b44525 B15360.104;43880 B15360.129;44872 B15360.106;44938 B15360.162;45033 B15360.108\
      \x3b45199 B15360.131;45273 B15360.110;45486 B15360.132;45586 B15360.112;45203 B15360.133\
      \x3b45275 B15360.114;45489 B15360.134;45587 B15360.116;45893 B15360.135;45977 B15360.118\
      \x3b46100 B15360.136;46159 B15360.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15456


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13176 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-224215) 8388608, degreeTerms% "13176 1;1318\
    0 -1;24384 -1;25543 -1;31705 -1;33024 -1;32782 -1;35416 -1;39040 -1;39705 -1;32812 -1;3541\
    8 -1;39042 -1;39707 -1;43978 -1;44112 -1;44408 -1;44525 -1;32977 -1;35560 -1;44938 -1;4503\
    3 -1;41283 -1;41780 -1;45486 -1;45586 -1;41313 -1;41783 -1;45489 -1;45587 -1;45839 -1;4606\
    0 -1;46100 -1;46159 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13180 B15360.88;24384 B15360.137;25543 B15360.91;31705 B15360.122;33024 B15360.92;32782 B\
      15360.138;35416 B15360.95;39040 B15360.124;39705 B15360.96;32812 B15360.139;35418 B15360\
      .99;39042 B15360.126;39707 B15360.100;43978 B15360.140;44112 B15360.103;44408 B15360.128\
      \x3b44525 B15360.104;32977 B15360.141;35560 B15360.107;44938 B15360.162;45033 B15360.108\
      \x3b41283 B15360.142;41780 B15360.111;45486 B15360.132;45586 B15360.112;41313 B15360.143\
      \x3b41783 B15360.115;45489 B15360.134;45587 B15360.116;45839 B15360.144;46060 B15360.119\
      \x3b46100 B15360.136;46159 B15360.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13176 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1499667) 67108864, degreeTerms% "13176 1;13\
    179 -1;26787 -1;28858 -1;31777 -1;33749 -1;32782 -1;35416 -1;39040 -1;39705 -1;38189 -1;38\
    669 -1;39951 -1;40511 -1;43978 -1;44112 -1;44408 -1;44525 -1;38973 -1;41093 -1;45199 -1;45\
    273 -1;41283 -1;41780 -1;45486 -1;45586 -1;45656 -1;45704 -1;45893 -1;45977 -1;45839 -1;46\
    060 -1;46100 -1;46159 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13179 B15360.88;26787 B15360.146;28858 B15360.93;31777 B15360.123;33749 B15360.94;32782 B\
      15360.138;35416 B15360.95;39040 B15360.124;39705 B15360.96;38189 B15360.147;38669 B15360\
      .101;39951 B15360.127;40511 B15360.102;43978 B15360.140;44112 B15360.103;44408 B15360.12\
      8;44525 B15360.104;38973 B15360.148;41093 B15360.109;45199 B15360.131;45273 B15360.110;4\
      1283 B15360.142;41780 B15360.111;45486 B15360.132;45586 B15360.112;45656 B15360.149;4570\
      4 B15360.117;45893 B15360.135;45977 B15360.118;45839 B15360.144;46060 B15360.119;46100 B\
      15360.136;46159 B15360.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13176 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1770905) 67108864, degreeTerms% "13176 1;13\
    178 -1;26817 -1;28863 -1;31780 -1;33752 -1;32812 -1;35418 -1;39042 -1;39707 -1;38189 -1;38\
    669 -1;39951 -1;40511 -1;43978 -1;44112 -1;44408 -1;44525 -1;39025 -1;41097 -1;45203 -1;45\
    275 -1;41313 -1;41783 -1;45489 -1;45587 -1;45656 -1;45704 -1;45893 -1;45977 -1;45839 -1;46\
    060 -1;46100 -1;46159 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13178 B15360.88;26817 B15360.161;28863 B15360.97;31780 B15360.125;33752 B15360.98;32812 B15360\
    .139;35418 B15360.99;39042 B15360.126;39707 B15360.100;38189 B15360.147;38669 B15360.101;3995\
    1 B15360.127;40511 B15360.102;43978 B15360.140;44112 B15360.103;44408 B15360.128;44525 B15360.\
    104;39025 B15360.151;41097 B15360.113;45203 B15360.133;45275 B15360.114;41313 B15360.143;4178\
    3 B15360.115;45489 B15360.134;45587 B15360.116;45656 B15360.149;45704 B15360.117;45893 B15360.\
    135;45977 B15360.118;45839 B15360.144;46060 B15360.119;46100 B15360.136;46159 B15360.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13176 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-952327) 33554432, degreeTerms% "13176 1;13177 -\
    1;30929 -1;32499 -1;43880 -1;44872 -1;32977 -1;35560 -1;44938 -1;45033 -1;38973 -1;41093 -1;45\
    199 -1;45273 -1;41283 -1;41780 -1;45486 -1;45586 -1;39025 -1;41097 -1;45203 -1;45275 -1;41313 \
    -1;41783 -1;45489 -1;45587 -1;45656 -1;45704 -1;45893 -1;45977 -1;45839 -1;46060 -1;46100 -1;4\
    6159 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13177 B15360.88;30929 B15360.150;32499 B15360.105;43880 B15360.129;44872 B15360.106;32977 B153\
    60.141;35560 B15360.107;44938 B15360.162;45033 B15360.108;38973 B15360.148;41093 B15360.109;45\
    199 B15360.131;45273 B15360.110;41283 B15360.142;41780 B15360.111;45486 B15360.132;45586 B1536\
    0.112;39025 B15360.151;41097 B15360.113;45203 B15360.133;45275 B15360.114;41313 B15360.143;417\
    83 B15360.115;45489 B15360.134;45587 B15360.116;45656 B15360.149;45704 B15360.117;45893 B15360\
    .135;45977 B15360.118;45839 B15360.144;46060 B15360.119;46100 B15360.136;46159 B15360.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13183 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-103629) 16777216, degreeTerms% "13183 1;13188 -\
    1;22443 -1;23878 -1;25546 -1;33026 -1;28859 -2;33750 -2;35419 -2;39709 -2;38668 -1;40510 -1;44\
    113 -1;44526 -1;32501 -1;44873 -1;35565 -1;45036 -1;41095 -2;45274 -2;41785 -2;45588 -2;45705 \
    -1;45978 -1;46061 -1;46160 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13188 B15360.88;22443 B15360.89;23878 B15360.90;25546 B15360.91;33026 B15360.92;28859 B15360.9\
    3;33750 B15360.94;35419 B15360.95;39709 B15360.96;28859 B15360.97;33750 B15360.98;35419 B15360\
    .99;39709 B15360.100;38668 B15360.101;40510 B15360.102;44113 B15360.103;44526 B15360.104;3250\
    1 B15360.105;44873 B15360.106;35565 B15360.107;45036 B15360.108;41095 B15360.109;45274 B15360.\
    110;41785 B15360.111;45588 B15360.112;41095 B15360.113;45274 B15360.114;41785 B15360.115;4558\
    8 B15360.116;45705 B15360.117;45978 B15360.118;46061 B15360.119;46160 B15360.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13183 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (221729) 33554432, degreeTerms% "13183 1;1318\
    7 -1;23288 -1;23878 -1;31707 -1;33026 -1;31778 -2;33750 -2;39044 -2;39709 -2;39950 -1;4051\
    0 -1;44410 -1;44526 -1;43881 -1;44873 -1;44949 -1;45036 -1;45201 -2;45274 -2;45491 -2;4558\
    8 -2;45894 -1;45978 -1;46101 -1;46160 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13187 B15360.88;23288 B15360.121;23878 B15360.90;31707 B15360.122;33026 B15360.92;31778 B\
      15360.123;33750 B15360.94;39044 B15360.124;39709 B15360.96;31778 B15360.125;33750 B15360\
      .98;39044 B15360.126;39709 B15360.100;39950 B15360.127;40510 B15360.102;44410 B15360.128\
      \x3b44526 B15360.104;43881 B15360.129;44873 B15360.106;44949 B15360.130;45036 B15360.108\
      \x3b45201 B15360.131;45274 B15360.110;45491 B15360.132;45588 B15360.112;45201 B15360.133\
      \x3b45274 B15360.114;45491 B15360.134;45588 B15360.116;45894 B15360.135;45978 B15360.118\
      \x3b46101 B15360.136;46160 B15360.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13183 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-169079) 33554432, degreeTerms% "13183 1;13186 -\
    1;24400 -1;25546 -1;31707 -1;33026 -1;32833 -2;35419 -2;39044 -2;39709 -2;43980 -1;44113 -1;44\
    410 -1;44526 -1;33014 -1;35565 -1;44949 -1;45036 -1;41337 -2;41785 -2;45491 -2;45588 -2;45872 \
    -1;46061 -1;46101 -1;46160 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13186 B15360.88;24400 B15360.137;25546 B15360.91;31707 B15360.122;33026 B15360.92;32833 B\
      15360.138;35419 B15360.95;39044 B15360.124;39709 B15360.96;32833 B15360.139;35419 B15360\
      .99;39044 B15360.126;39709 B15360.100;43980 B15360.140;44113 B15360.103;44410 B15360.128\
      \x3b44526 B15360.104;33014 B15360.141;35565 B15360.107;44949 B15360.130;45036 B15360.108\
      \x3b41337 B15360.142;41785 B15360.111;45491 B15360.132;45588 B15360.112;41337 B15360.143\
      \x3b41785 B15360.115;45491 B15360.134;45588 B15360.116;45872 B15360.144;46061 B15360.119\
      \x3b46101 B15360.136;46160 B15360.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13183 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-30091) 16777216, degreeTerms% "13183 1;1318\
    5 -1;26796 -1;28859 -1;31778 -1;33750 -1;32833 -1;35419 -1;39044 -1;39709 -1;38188 -1;3866\
    8 -1;39950 -1;40510 -1;43980 -1;44113 -1;44410 -1;44526 -1;38983 -1;41095 -1;45201 -1;4527\
    4 -1;41337 -1;41785 -1;45491 -1;45588 -1;45661 -1;45705 -1;45894 -1;45978 -1;45872 -1;4606\
    1 -1;46101 -1;46160 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13185 B15360.145;26796 B15360.146;28859 B15360.93;31778 B15360.123;33750 B15360.94;32833 B1536\
    0.138;35419 B15360.95;39044 B15360.124;39709 B15360.96;38188 B15360.147;38668 B15360.101;3995\
    0 B15360.127;40510 B15360.102;43980 B15360.140;44113 B15360.103;44410 B15360.128;44526 B15360.\
    104;38983 B15360.148;41095 B15360.109;45201 B15360.131;45274 B15360.110;41337 B15360.142;4178\
    5 B15360.111;45491 B15360.132;45588 B15360.112;45661 B15360.149;45705 B15360.117;45894 B15360.\
    135;45978 B15360.118;45872 B15360.144;46061 B15360.119;46101 B15360.136;46160 B15360.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-30091) 16777216, degreeTerms% "13183 1;1318\
    5 -1;26796 -1;28859 -1;31778 -1;33750 -1;32833 -1;35419 -1;39044 -1;39709 -1;38188 -1;3866\
    8 -1;39950 -1;40510 -1;43980 -1;44113 -1;44410 -1;44526 -1;38983 -1;41095 -1;45201 -1;4527\
    4 -1;41337 -1;41785 -1;45491 -1;45588 -1;45661 -1;45705 -1;45894 -1;45978 -1;45872 -1;4606\
    1 -1;46101 -1;46160 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13183 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-180655) 16777216, degreeTerms% "13183 1;13184 -\
    1;30931 -1;32501 -1;43881 -1;44873 -1;33014 -1;35565 -1;44949 -1;45036 -1;38983 -2;41095 -2;45\
    201 -2;45274 -2;41337 -2;41785 -2;45491 -2;45588 -2;45661 -1;45705 -1;45894 -1;45978 -1;45872 \
    -1;46061 -1;46101 -1;46160 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13184 B15360.88;30931 B15360.150;32501 B15360.105;43881 B15360.129;44873 B15360.106;33014 B153\
    60.141;35565 B15360.107;44949 B15360.130;45036 B15360.108;38983 B15360.148;41095 B15360.109;45\
    201 B15360.131;45274 B15360.110;41337 B15360.142;41785 B15360.111;45491 B15360.132;45588 B1536\
    0.112;38983 B15360.151;41095 B15360.113;45201 B15360.133;45274 B15360.114;41337 B15360.143;417\
    85 B15360.115;45491 B15360.134;45588 B15360.116;45661 B15360.149;45705 B15360.117;45894 B15360\
    .135;45978 B15360.118;45872 B15360.144;46061 B15360.119;46101 B15360.136;46160 B15360.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13189 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-850651) 33554432, degreeTerms% "13189 1;13194 \
    -1;22444 -1;23879 -1;25528 -1;33027 -1;28864 -2;33765 -2;35394 -2;39710 -2;38683 -1;40521 -1;4\
    4114 -1;44527 -1;32476 -1;44865 -1;35535 -1;45011 -1;41070 -2;45262 -2;41728 -2;45561 -2;4568\
    6 -1;45979 -1;46040 -1;46161 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13194 B15360.88;22444 B15360.89;23879 B15360.90;25528 B15360.91;33027 B15360.92;28864 B15360.9\
    3;33765 B15360.94;35394 B15360.95;39710 B15360.96;28864 B15360.97;33765 B15360.98;35394 B15360\
    .99;39710 B15360.100;38683 B15360.101;40521 B15360.102;44114 B15360.103;44527 B15360.104;3247\
    6 B15360.105;44865 B15360.163;35535 B15360.107;45011 B15360.108;41070 B15360.152;45262 B15360.\
    153;41728 B15360.111;45561 B15360.154;41070 B15360.155;45262 B15360.156;41728 B15360.115;4556\
    1 B15360.157;45686 B15360.158;45979 B15360.118;46040 B15360.159;46161 B15360.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13189 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1546853) 67108864, degreeTerms% "13189 1;1\
    3193 -1;23310 -1;23879 -1;31716 -1;33027 -1;31819 -2;33765 -2;39045 -2;39710 -2;39986 -1;4\
    0521 -1;44411 -1;44527 -1;43908 -1;44865 -1;44926 -1;45011 -1;45184 -2;45262 -2;45456 -2;4\
    5561 -2;45895 -1;45979 -1;46102 -1;46161 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13193 B15360.88;23310 B15360.121;23879 B15360.90;31716 B15360.122;33027 B15360.92;31819 B\
      15360.123;33765 B15360.94;39045 B15360.124;39710 B15360.96;31819 B15360.125;33765 B15360\
      .98;39045 B15360.126;39710 B15360.100;39986 B15360.127;40521 B15360.102;44411 B15360.128\
      \x3b44527 B15360.104;43908 B15360.129;44865 B15360.163;44926 B15360.130;45011 B15360.108\
      \x3b45184 B15360.131;45262 B15360.153;45456 B15360.132;45561 B15360.154;45184 B15360.133\
      \x3b45262 B15360.156;45456 B15360.134;45561 B15360.157;45895 B15360.135;45979 B15360.118\
      \x3b46102 B15360.136;46161 B15360.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13189 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-335917) 16777216, degreeTerms% "13189 1;13192 \
    -1;24364 -1;25528 -1;31716 -1;33027 -1;32786 -2;35394 -2;39045 -2;39710 -2;43982 -1;44114 -1;4\
    4411 -1;44527 -1;32958 -1;35535 -1;44926 -1;45011 -1;41264 -2;41728 -2;45456 -2;45561 -2;4581\
    2 -1;46040 -1;46102 -1;46161 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13192 B15360.88;24364 B15360.137;25528 B15360.91;31716 B15360.122;33027 B15360.92;32786 B\
      15360.138;35394 B15360.95;39045 B15360.124;39710 B15360.96;32786 B15360.139;35394 B15360\
      .99;39045 B15360.126;39710 B15360.100;43982 B15360.140;44114 B15360.103;44411 B15360.128\
      \x3b44527 B15360.104;32958 B15360.141;35535 B15360.107;44926 B15360.130;45011 B15360.108\
      \x3b41264 B15360.142;41728 B15360.111;45456 B15360.132;45561 B15360.154;41264 B15360.143\
      \x3b41728 B15360.115;45456 B15360.134;45561 B15360.157;45812 B15360.144;46040 B15360.159\
      \x3b46102 B15360.136;46161 B15360.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13189 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1440869) 67108864, degreeTerms% "13189 1;1\
    3191 -1;26818 -1;28864 -1;31819 -1;33765 -1;32786 -1;35394 -1;39045 -1;39710 -1;38202 -1;3\
    8683 -1;39986 -1;40521 -1;43982 -1;44114 -1;44411 -1;44527 -1;39017 -1;41070 -1;45184 -1;4\
    5262 -1;41264 -1;41728 -1;45456 -1;45561 -1;45625 -1;45686 -1;45895 -1;45979 -1;45812 -1;4\
    6040 -1;46102 -1;46161 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13191 B15360.145;26818 B15360.146;28864 B15360.93;31819 B15360.123;33765 B15360.94;32786 B1536\
    0.138;35394 B15360.95;39045 B15360.124;39710 B15360.96;38202 B15360.147;38683 B15360.101;3998\
    6 B15360.127;40521 B15360.102;43982 B15360.140;44114 B15360.103;44411 B15360.128;44527 B15360.\
    104;39017 B15360.148;41070 B15360.152;45184 B15360.131;45262 B15360.153;41264 B15360.142;4172\
    8 B15360.111;45456 B15360.132;45561 B15360.154;45625 B15360.149;45686 B15360.158;45895 B15360.\
    135;45979 B15360.118;45812 B15360.144;46040 B15360.159;46102 B15360.136;46161 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1440869) 67108864, degreeTerms% "13189 1;1\
    3191 -1;26818 -1;28864 -1;31819 -1;33765 -1;32786 -1;35394 -1;39045 -1;39710 -1;38202 -1;3\
    8683 -1;39986 -1;40521 -1;43982 -1;44114 -1;44411 -1;44527 -1;39017 -1;41070 -1;45184 -1;4\
    5262 -1;41264 -1;41728 -1;45456 -1;45561 -1;45625 -1;45686 -1;45895 -1;45979 -1;45812 -1;4\
    6040 -1;46102 -1;46161 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13189 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1447609) 67108864, degreeTerms% "13189 1;1\
    3190 -1;30915 -1;32476 -1;43908 -1;44865 -1;32958 -1;35535 -1;44926 -1;45011 -1;39017 -2;4\
    1070 -2;45184 -2;45262 -2;41264 -2;41728 -2;45456 -2;45561 -2;45625 -1;45686 -1;45895 -1;4\
    5979 -1;45812 -1;46040 -1;46102 -1;46161 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13190 B15360.88;30915 B15360.150;32476 B15360.105;43908 B15360.129;44865 B15360.163;32958 B153\
    60.141;35535 B15360.107;44926 B15360.130;45011 B15360.108;39017 B15360.148;41070 B15360.152;45\
    184 B15360.131;45262 B15360.153;41264 B15360.142;41728 B15360.111;45456 B15360.132;45561 B1536\
    0.154;39017 B15360.151;41070 B15360.155;45184 B15360.133;45262 B15360.156;41264 B15360.143;417\
    28 B15360.115;45456 B15360.134;45561 B15360.157;45625 B15360.149;45686 B15360.158;45895 B15360\
    .135;45979 B15360.118;45812 B15360.144;46040 B15360.159;46102 B15360.136;46161 B15360.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15472


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13195 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-308627) 33554432, degreeTerms% "13195 1;13201 -\
    1;22445 -1;23880 -1;25530 -1;33028 -1;28843 -1;33754 -1;35395 -1;39711 -1;28865 -1;33766 -1;35\
    398 -1;39713 -1;38673 -1;40514 -1;44115 -1;44529 -1;32477 -1;44866 -1;35537 -1;45012 -1;41071 \
    -1;45263 -1;41729 -1;45562 -1;41075 -1;45267 -1;41733 -1;45566 -1;45689 -1;45980 -1;46043 -1;4\
    6162 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13201 B15360.88;22445 B15360.89;23880 B15360.90;25530 B15360.91;33028 B15360.92;28843 B15360.9\
    3;33754 B15360.94;35395 B15360.95;39711 B15360.96;28865 B15360.97;33766 B15360.98;35398 B15360\
    .99;39713 B15360.100;38673 B15360.101;40514 B15360.102;44115 B15360.103;44529 B15360.104;3247\
    7 B15360.105;44866 B15360.163;35537 B15360.107;45012 B15360.108;41071 B15360.152;45263 B15360.\
    160;41729 B15360.111;45562 B15360.154;41075 B15360.155;45267 B15360.156;41733 B15360.115;4556\
    6 B15360.157;45689 B15360.158;45980 B15360.118;46043 B15360.159;46162 B15360.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13195 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1553163) 67108864, degreeTerms% "13195 1;13\
    200 -1;23311 -1;23880 -1;31717 -1;33028 -1;31812 -1;33754 -1;39046 -1;39711 -1;31820 -1;33\
    766 -1;39047 -1;39713 -1;39979 -1;40514 -1;44412 -1;44529 -1;43909 -1;44866 -1;44927 -1;45\
    012 -1;45172 -1;45263 -1;45457 -1;45562 -1;45187 -1;45267 -1;45460 -1;45566 -1;45896 -1;45\
    980 -1;46103 -1;46162 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13200 B15360.88;23311 B15360.121;23880 B15360.90;31717 B15360.122;33028 B15360.92;31812 B\
      15360.123;33754 B15360.94;39046 B15360.124;39711 B15360.96;31820 B15360.125;33766 B15360\
      .98;39047 B15360.126;39713 B15360.100;39979 B15360.127;40514 B15360.102;44412 B15360.128\
      \x3b44529 B15360.104;43909 B15360.129;44866 B15360.163;44927 B15360.130;45012 B15360.108\
      \x3b45172 B15360.131;45263 B15360.160;45457 B15360.132;45562 B15360.154;45187 B15360.133\
      \x3b45267 B15360.156;45460 B15360.134;45566 B15360.157;45896 B15360.135;45980 B15360.118\
      \x3b46103 B15360.136;46162 B15360.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13195 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-8893) 524288, degreeTerms% "13195 1;13199 -1;24\
    369 -1;25530 -1;31717 -1;33028 -1;32790 -1;35395 -1;39046 -1;39711 -1;32795 -1;35398 -1;39047 \
    -1;39713 -1;43983 -1;44115 -1;44412 -1;44529 -1;32965 -1;35537 -1;44927 -1;45012 -1;41269 -1;4\
    1729 -1;45457 -1;45562 -1;41272 -1;41733 -1;45460 -1;45566 -1;45817 -1;46043 -1;46103 -1;4616\
    2 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13199 B15360.88;24369 B15360.137;25530 B15360.91;31717 B15360.122;33028 B15360.92;32790 B\
      15360.138;35395 B15360.95;39046 B15360.124;39711 B15360.96;32795 B15360.139;35398 B15360\
      .99;39047 B15360.126;39713 B15360.100;43983 B15360.140;44115 B15360.103;44412 B15360.128\
      \x3b44529 B15360.104;32965 B15360.141;35537 B15360.107;44927 B15360.130;45012 B15360.108\
      \x3b41269 B15360.142;41729 B15360.111;45457 B15360.132;45562 B15360.154;41272 B15360.143\
      \x3b41733 B15360.115;45460 B15360.134;45566 B15360.157;45817 B15360.144;46043 B15360.159\
      \x3b46103 B15360.136;46162 B15360.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13195 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-318495) 16777216, degreeTerms% "13195 1;13198 -\
    1;26778 -1;28843 -1;31812 -1;33754 -1;32790 -1;35395 -1;39046 -1;39711 -1;38193 -1;38673 -1;39\
    979 -1;40514 -1;43983 -1;44115 -1;44412 -1;44529 -1;38961 -1;41071 -1;45172 -1;45263 -1;41269 \
    -1;41729 -1;45457 -1;45562 -1;45627 -1;45689 -1;45896 -1;45980 -1;45817 -1;46043 -1;46103 -1;4\
    6162 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13198 B15360.88;26778 B15360.146;28843 B15360.93;31812 B15360.123;33754 B15360.94;32790 B\
      15360.138;35395 B15360.95;39046 B15360.124;39711 B15360.96;38193 B15360.147;38673 B15360\
      .101;39979 B15360.127;40514 B15360.102;43983 B15360.140;44115 B15360.103;44412 B15360.12\
      8;44529 B15360.104;38961 B15360.148;41071 B15360.152;45172 B15360.131;45263 B15360.160;4\
      1269 B15360.142;41729 B15360.111;45457 B15360.132;45562 B15360.154;45627 B15360.149;4568\
      9 B15360.158;45896 B15360.135;45980 B15360.118;45817 B15360.144;46043 B15360.159;46103 B\
      15360.136;46162 B15360.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13195 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1010293) 67108864, degreeTerms% "13195 1;13\
    197 -1;26819 -1;28865 -1;31820 -1;33766 -1;32795 -1;35398 -1;39047 -1;39713 -1;38193 -1;38\
    673 -1;39979 -1;40514 -1;43983 -1;44115 -1;44412 -1;44529 -1;39019 -1;41075 -1;45187 -1;45\
    267 -1;41272 -1;41733 -1;45460 -1;45566 -1;45627 -1;45689 -1;45896 -1;45980 -1;45817 -1;46\
    043 -1;46103 -1;46162 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13197 B15360.88;26819 B15360.161;28865 B15360.97;31820 B15360.125;33766 B15360.98;32795 B15360\
    .139;35398 B15360.99;39047 B15360.126;39713 B15360.100;38193 B15360.147;38673 B15360.101;3997\
    9 B15360.127;40514 B15360.102;43983 B15360.140;44115 B15360.103;44412 B15360.128;44529 B15360.\
    104;39019 B15360.151;41075 B15360.155;45187 B15360.133;45267 B15360.156;41272 B15360.143;4173\
    3 B15360.115;45460 B15360.134;45566 B15360.157;45627 B15360.149;45689 B15360.158;45896 B15360.\
    135;45980 B15360.118;45817 B15360.144;46043 B15360.159;46103 B15360.136;46162 B15360.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13195 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-788641) 67108864, degreeTerms% "13195 1;13196 -\
    1;30916 -1;32477 -1;43909 -1;44866 -1;32965 -1;35537 -1;44927 -1;45012 -1;38961 -1;41071 -1;45\
    172 -1;45263 -1;41269 -1;41729 -1;45457 -1;45562 -1;39019 -1;41075 -1;45187 -1;45267 -1;41272 \
    -1;41733 -1;45460 -1;45566 -1;45627 -1;45689 -1;45896 -1;45980 -1;45817 -1;46043 -1;46103 -1;4\
    6162 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13196 B15360.88;30916 B15360.150;32477 B15360.105;43909 B15360.129;44866 B15360.163;32965 B153\
    60.141;35537 B15360.107;44927 B15360.130;45012 B15360.108;38961 B15360.148;41071 B15360.152;45\
    172 B15360.131;45263 B15360.160;41269 B15360.142;41729 B15360.111;45457 B15360.132;45562 B1536\
    0.154;39019 B15360.151;41075 B15360.155;45187 B15360.133;45267 B15360.156;41272 B15360.143;417\
    33 B15360.115;45460 B15360.134;45566 B15360.157;45627 B15360.149;45689 B15360.158;45896 B15360\
    .135;45980 B15360.118;45817 B15360.144;46043 B15360.159;46103 B15360.136;46162 B15360.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13202 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-695363) 67108864, degreeTerms% "13202 1;13207 -\
    1;22446 -1;23881 -1;25531 -1;33030 -1;28866 -2;33768 -2;35397 -2;39714 -2;38685 -1;40523 -1;44\
    116 -1;44530 -1;32467 -1;44868 -1;35536 -1;45014 -1;41072 -2;45266 -2;41730 -2;45565 -2;45687 \
    -1;45981 -1;46041 -1;46163 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13207 B15360.88;22446 B15360.89;23881 B15360.90;25531 B15360.91;33030 B15360.92;28866 B15360.9\
    3;33768 B15360.94;35397 B15360.95;39714 B15360.96;28866 B15360.97;33768 B15360.98;35397 B15360\
    .99;39714 B15360.100;38685 B15360.101;40523 B15360.102;44116 B15360.103;44530 B15360.104;3246\
    7 B15360.105;44868 B15360.163;35536 B15360.107;45014 B15360.108;41072 B15360.152;45266 B15360.\
    153;41730 B15360.111;45565 B15360.154;41072 B15360.155;45266 B15360.156;41730 B15360.115;4556\
    5 B15360.157;45687 B15360.158;45981 B15360.118;46041 B15360.159;46163 B15360.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13202 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2073121) 67108864, degreeTerms% "13202 1;13206 \
    -1;23312 -1;23881 -1;31718 -1;33030 -1;31821 -2;33768 -2;39048 -2;39714 -2;39987 -1;40523 -1;4\
    4413 -1;44530 -1;43899 -1;44868 -1;44929 -1;45014 -1;45186 -2;45266 -2;45459 -2;45565 -2;4589\
    7 -1;45981 -1;46104 -1;46163 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13206 B15360.88;23312 B15360.121;23881 B15360.90;31718 B15360.122;33030 B15360.92;31821 B\
      15360.123;33768 B15360.94;39048 B15360.124;39714 B15360.96;31821 B15360.125;33768 B15360\
      .98;39048 B15360.126;39714 B15360.100;39987 B15360.127;40523 B15360.102;44413 B15360.128\
      \x3b44530 B15360.104;43899 B15360.129;44868 B15360.163;44929 B15360.130;45014 B15360.108\
      \x3b45186 B15360.131;45266 B15360.153;45459 B15360.132;45565 B15360.154;45186 B15360.133\
      \x3b45266 B15360.156;45459 B15360.134;45565 B15360.157;45897 B15360.135;45981 B15360.118\
      \x3b46104 B15360.136;46163 B15360.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13202 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-363295) 33554432, degreeTerms% "13202 1;13205 -\
    1;24370 -1;25531 -1;31718 -1;33030 -1;32794 -2;35397 -2;39048 -2;39714 -2;43984 -1;44116 -1;44\
    413 -1;44530 -1;32962 -1;35536 -1;44929 -1;45014 -1;41270 -2;41730 -2;45459 -2;45565 -2;45816 \
    -1;46041 -1;46104 -1;46163 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13205 B15360.88;24370 B15360.137;25531 B15360.91;31718 B15360.122;33030 B15360.92;32794 B\
      15360.138;35397 B15360.95;39048 B15360.124;39714 B15360.96;32794 B15360.139;35397 B15360\
      .99;39048 B15360.126;39714 B15360.100;43984 B15360.140;44116 B15360.103;44413 B15360.128\
      \x3b44530 B15360.104;32962 B15360.141;35536 B15360.107;44929 B15360.130;45014 B15360.108\
      \x3b41270 B15360.142;41730 B15360.111;45459 B15360.132;45565 B15360.154;41270 B15360.143\
      \x3b41730 B15360.115;45459 B15360.134;45565 B15360.157;45816 B15360.144;46041 B15360.159\
      \x3b46104 B15360.136;46163 B15360.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13202 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-128647) 33554432, degreeTerms% "13202 1;13204 -\
    1;26820 -1;28866 -1;31821 -1;33768 -1;32794 -1;35397 -1;39048 -1;39714 -1;38203 -1;38685 -1;39\
    987 -1;40523 -1;43984 -1;44116 -1;44413 -1;44530 -1;38999 -1;41072 -1;45186 -1;45266 -1;41270 \
    -1;41730 -1;45459 -1;45565 -1;45626 -1;45687 -1;45897 -1;45981 -1;45816 -1;46041 -1;46104 -1;4\
    6163 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13204 B15360.145;26820 B15360.146;28866 B15360.93;31821 B15360.123;33768 B15360.94;32794 B1536\
    0.138;35397 B15360.95;39048 B15360.124;39714 B15360.96;38203 B15360.147;38685 B15360.101;3998\
    7 B15360.127;40523 B15360.102;43984 B15360.140;44116 B15360.103;44413 B15360.128;44530 B15360.\
    104;38999 B15360.148;41072 B15360.152;45186 B15360.131;45266 B15360.153;41270 B15360.142;4173\
    0 B15360.111;45459 B15360.132;45565 B15360.154;45626 B15360.149;45687 B15360.158;45897 B15360.\
    135;45981 B15360.118;45816 B15360.144;46041 B15360.159;46104 B15360.136;46163 B15360.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-128647) 33554432, degreeTerms% "13202 1;13\
    204 -1;26820 -1;28866 -1;31821 -1;33768 -1;32794 -1;35397 -1;39048 -1;39714 -1;38203 -1;38\
    685 -1;39987 -1;40523 -1;43984 -1;44116 -1;44413 -1;44530 -1;38999 -1;41072 -1;45186 -1;45\
    266 -1;41270 -1;41730 -1;45459 -1;45565 -1;45626 -1;45687 -1;45897 -1;45981 -1;45816 -1;46\
    041 -1;46104 -1;46163 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13202 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-444395) 67108864, degreeTerms% "13202 1;13203 \
    -1;30894 -1;32467 -1;43899 -1;44868 -1;32962 -1;35536 -1;44929 -1;45014 -1;38999 -2;41072 -2;4\
    5186 -2;45266 -2;41270 -2;41730 -2;45459 -2;45565 -2;45626 -1;45687 -1;45897 -1;45981 -1;4581\
    6 -1;46041 -1;46104 -1;46163 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13203 B15360.88;30894 B15360.150;32467 B15360.105;43899 B15360.129;44868 B15360.163;32962 B153\
    60.141;35536 B15360.107;44929 B15360.130;45014 B15360.108;38999 B15360.148;41072 B15360.152;45\
    186 B15360.131;45266 B15360.153;41270 B15360.142;41730 B15360.111;45459 B15360.132;45565 B1536\
    0.154;38999 B15360.151;41072 B15360.155;45186 B15360.133;45266 B15360.156;41270 B15360.143;417\
    30 B15360.115;45459 B15360.134;45565 B15360.157;45626 B15360.149;45687 B15360.158;45897 B15360\
    .135;45981 B15360.118;45816 B15360.144;46041 B15360.159;46104 B15360.136;46163 B15360.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13208 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-421889) 33554432, degreeTerms% "13208 1;13213 \
    -1;22448 -1;23882 -1;25533 -1;33031 -1;28871 -2;33769 -2;35400 -2;39715 -2;38686 -1;40524 -1;4\
    4117 -1;44531 -1;32483 -1;44870 -1;35540 -1;45016 -1;41077 -2;45269 -2;41736 -2;45569 -2;4569\
    2 -1;45985 -1;46047 -1;46167 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13213 B15360.88;22448 B15360.89;23882 B15360.90;25533 B15360.91;33031 B15360.92;28871 B15360.9\
    3;33769 B15360.94;35400 B15360.95;39715 B15360.96;28871 B15360.97;33769 B15360.98;35400 B15360\
    .99;39715 B15360.100;38686 B15360.101;40524 B15360.102;44117 B15360.103;44531 B15360.104;3248\
    3 B15360.105;44870 B15360.163;35540 B15360.107;45016 B15360.108;41077 B15360.152;45269 B15360.\
    153;41736 B15360.111;45569 B15360.154;41077 B15360.155;45269 B15360.156;41736 B15360.115;4556\
    9 B15360.157;45692 B15360.158;45985 B15360.118;46047 B15360.159;46167 B15360.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13208 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-754577) 67108864, degreeTerms% "13208 1;13212 \
    -1;23292 -1;23882 -1;31702 -1;33031 -1;31785 -2;33769 -2;39049 -2;39715 -2;39957 -1;40524 -1;4\
    4414 -1;44531 -1;43886 -1;44870 -1;44928 -1;45016 -1;45191 -2;45269 -2;45463 -2;45569 -2;4590\
    1 -1;45985 -1;46108 -1;46167 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13212 B15360.88;23292 B15360.121;23882 B15360.90;31702 B15360.164;33031 B15360.92;31785 B\
      15360.123;33769 B15360.94;39049 B15360.124;39715 B15360.96;31785 B15360.125;33769 B15360\
      .98;39049 B15360.126;39715 B15360.100;39957 B15360.127;40524 B15360.102;44414 B15360.128\
      \x3b44531 B15360.104;43886 B15360.129;44870 B15360.163;44928 B15360.162;45016 B15360.108\
      \x3b45191 B15360.131;45269 B15360.153;45463 B15360.132;45569 B15360.154;45191 B15360.133\
      \x3b45269 B15360.156;45463 B15360.134;45569 B15360.157;45901 B15360.135;45985 B15360.118\
      \x3b46108 B15360.136;46167 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13208 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-444375) 67108864, degreeTerms% "13208 1;13211 \
    -1;24365 -1;25533 -1;31702 -1;33031 -1;32787 -2;35400 -2;39049 -2;39715 -2;43985 -1;44117 -1;4\
    4414 -1;44531 -1;32960 -1;35540 -1;44928 -1;45016 -1;41267 -2;41736 -2;45463 -2;45569 -2;4581\
    5 -1;46047 -1;46108 -1;46167 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13211 B15360.88;24365 B15360.137;25533 B15360.91;31702 B15360.164;33031 B15360.92;32787 B\
      15360.138;35400 B15360.95;39049 B15360.124;39715 B15360.96;32787 B15360.139;35400 B15360\
      .99;39049 B15360.126;39715 B15360.100;43985 B15360.140;44117 B15360.103;44414 B15360.128\
      \x3b44531 B15360.104;32960 B15360.141;35540 B15360.107;44928 B15360.162;45016 B15360.108\
      \x3b41267 B15360.142;41736 B15360.111;45463 B15360.132;45569 B15360.154;41267 B15360.143\
      \x3b41736 B15360.115;45463 B15360.134;45569 B15360.157;45815 B15360.144;46047 B15360.159\
      \x3b46108 B15360.136;46167 B15360.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13208 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-568129) 67108864, degreeTerms% "13208 1;13\
    210 -1;26821 -1;28871 -1;31785 -1;33769 -1;32787 -1;35400 -1;39049 -1;39715 -1;38204 -1;38\
    686 -1;39957 -1;40524 -1;43985 -1;44117 -1;44414 -1;44531 -1;39020 -1;41077 -1;45191 -1;45\
    269 -1;41267 -1;41736 -1;45463 -1;45569 -1;45630 -1;45692 -1;45901 -1;45985 -1;45815 -1;46\
    047 -1;46108 -1;46167 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13210 B15360.145;26821 B15360.146;28871 B15360.93;31785 B15360.123;33769 B15360.94;32787 B1536\
    0.138;35400 B15360.95;39049 B15360.124;39715 B15360.96;38204 B15360.147;38686 B15360.101;3995\
    7 B15360.127;40524 B15360.102;43985 B15360.140;44117 B15360.103;44414 B15360.128;44531 B15360.\
    104;39020 B15360.148;41077 B15360.152;45191 B15360.131;45269 B15360.153;41267 B15360.142;4173\
    6 B15360.111;45463 B15360.132;45569 B15360.154;45630 B15360.149;45692 B15360.158;45901 B15360.\
    135;45985 B15360.118;45815 B15360.144;46047 B15360.159;46108 B15360.136;46167 B15360.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15472
end
end

/- ENReplay.Batches.Degree.B0242 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15488


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13208 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-568129) 67108864, degreeTerms% "13208 1;13210 -\
    1;26821 -1;28871 -1;31785 -1;33769 -1;32787 -1;35400 -1;39049 -1;39715 -1;38204 -1;38686 -1;39\
    957 -1;40524 -1;43985 -1;44117 -1;44414 -1;44531 -1;39020 -1;41077 -1;45191 -1;45269 -1;41267 \
    -1;41736 -1;45463 -1;45569 -1;45630 -1;45692 -1;45901 -1;45985 -1;45815 -1;46047 -1;46108 -1;4\
    6167 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13210 B15360.145;26821 B15360.146;28871 B15360.93;31785 B15360.123;33769 B15360.94;32787 B1536\
    0.138;35400 B15360.95;39049 B15360.124;39715 B15360.96;38204 B15360.147;38686 B15360.101;3995\
    7 B15360.127;40524 B15360.102;43985 B15360.140;44117 B15360.103;44414 B15360.128;44531 B15360.\
    104;39020 B15360.148;41077 B15360.152;45191 B15360.131;45269 B15360.153;41267 B15360.142;4173\
    6 B15360.111;45463 B15360.132;45569 B15360.154;45630 B15360.149;45692 B15360.158;45901 B15360.\
    135;45985 B15360.118;45815 B15360.144;46047 B15360.159;46108 B15360.136;46167 B15360.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13208 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-158157) 16777216, degreeTerms% "13208 1;13209 -\
    1;30919 -1;32483 -1;43886 -1;44870 -1;32960 -1;35540 -1;44928 -1;45016 -1;39020 -2;41077 -2;45\
    191 -2;45269 -2;41267 -2;41736 -2;45463 -2;45569 -2;45630 -1;45692 -1;45901 -1;45985 -1;45815 \
    -1;46047 -1;46108 -1;46167 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13209 B15360.88;30919 B15360.150;32483 B15360.105;43886 B15360.129;44870 B15360.163;32960 B153\
    60.141;35540 B15360.107;44928 B15360.162;45016 B15360.108;39020 B15360.148;41077 B15360.152;45\
    191 B15360.131;45269 B15360.153;41267 B15360.142;41736 B15360.111;45463 B15360.132;45569 B1536\
    0.154;39020 B15360.151;41077 B15360.155;45191 B15360.133;45269 B15360.156;41267 B15360.143;417\
    36 B15360.115;45463 B15360.134;45569 B15360.157;45630 B15360.149;45692 B15360.158;45901 B15360\
    .135;45985 B15360.118;45815 B15360.144;46047 B15360.159;46108 B15360.136;46167 B15360.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13214 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-313407) 33554432, degreeTerms% "13214 1;13219 -\
    1;22449 -1;23883 -1;25536 -1;33033 -1;28872 -2;33771 -2;35403 -2;39717 -2;38687 -1;40526 -1;44\
    118 -1;44533 -1;32480 -1;44872 -1;35541 -1;45019 -1;41082 -2;45275 -2;41741 -2;45575 -2;45694 \
    -1;45986 -1;46049 -1;46168 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13219 B15360.88;22449 B15360.89;23883 B15360.90;25536 B15360.91;33033 B15360.92;28872 B15360.9\
    3;33771 B15360.94;35403 B15360.95;39717 B15360.96;28872 B15360.97;33771 B15360.98;35403 B15360\
    .99;39717 B15360.100;38687 B15360.101;40526 B15360.102;44118 B15360.103;44533 B15360.104;3248\
    0 B15360.105;44872 B15360.163;35541 B15360.107;45019 B15360.108;41082 B15360.152;45275 B15360.\
    153;41741 B15360.111;45575 B15360.154;41082 B15360.155;45275 B15360.156;41741 B15360.115;4557\
    5 B15360.157;45694 B15360.158;45986 B15360.118;46049 B15360.159;46168 B15360.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13214 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-786473) 33554432, degreeTerms% "13214 1;13218 -\
    1;23299 -1;23883 -1;31710 -1;33033 -1;31804 -2;33771 -2;39051 -2;39717 -2;39972 -1;40526 -1;44\
    416 -1;44533 -1;43869 -1;44872 -1;44931 -1;45019 -1;45194 -2;45275 -2;45469 -2;45575 -2;45902 \
    -1;45986 -1;46109 -1;46168 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13218 B15360.88;23299 B15360.121;23883 B15360.90;31710 B15360.164;33033 B15360.92;31804 B\
      15360.123;33771 B15360.94;39051 B15360.124;39717 B15360.96;31804 B15360.125;33771 B15360\
      .98;39051 B15360.126;39717 B15360.100;39972 B15360.127;40526 B15360.102;44416 B15360.128\
      \x3b44533 B15360.104;43869 B15360.129;44872 B15360.163;44931 B15360.162;45019 B15360.108\
      \x3b45194 B15360.131;45275 B15360.153;45469 B15360.132;45575 B15360.154;45194 B15360.133\
      \x3b45275 B15360.156;45469 B15360.134;45575 B15360.157;45902 B15360.135;45986 B15360.118\
      \x3b46109 B15360.136;46168 B15360.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13214 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-309127) 33554432, degreeTerms% "13214 1;13217 -\
    1;24371 -1;25536 -1;31710 -1;33033 -1;32796 -2;35403 -2;39051 -2;39717 -2;43986 -1;44118 -1;44\
    416 -1;44533 -1;32963 -1;35541 -1;44931 -1;45019 -1;41276 -2;41741 -2;45469 -2;45575 -2;45820 \
    -1;46049 -1;46109 -1;46168 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13217 B15360.88;24371 B15360.137;25536 B15360.91;31710 B15360.164;33033 B15360.92;32796 B\
      15360.138;35403 B15360.95;39051 B15360.124;39717 B15360.96;32796 B15360.139;35403 B15360\
      .99;39051 B15360.126;39717 B15360.100;43986 B15360.140;44118 B15360.103;44416 B15360.128\
      \x3b44533 B15360.104;32963 B15360.141;35541 B15360.107;44931 B15360.162;45019 B15360.108\
      \x3b41276 B15360.142;41741 B15360.111;45469 B15360.132;45575 B15360.154;41276 B15360.143\
      \x3b41741 B15360.115;45469 B15360.134;45575 B15360.157;45820 B15360.144;46049 B15360.159\
      \x3b46109 B15360.136;46168 B15360.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13214 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3965) 1048576, degreeTerms% "13214 1;13216 \
    -1;26822 -1;28872 -1;31804 -1;33771 -1;32796 -1;35403 -1;39051 -1;39717 -1;38205 -1;38687 \
    -1;39972 -1;40526 -1;43986 -1;44118 -1;44416 -1;44533 -1;39006 -1;41082 -1;45194 -1;45275 \
    -1;41276 -1;41741 -1;45469 -1;45575 -1;45632 -1;45694 -1;45902 -1;45986 -1;45820 -1;46049 \
    -1;46109 -1;46168 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13216 B15360.145;26822 B15360.146;28872 B15360.93;31804 B15360.123;33771 B15360.94;32796 B1536\
    0.138;35403 B15360.95;39051 B15360.124;39717 B15360.96;38205 B15360.147;38687 B15360.101;3997\
    2 B15360.127;40526 B15360.102;43986 B15360.140;44118 B15360.103;44416 B15360.128;44533 B15360.\
    104;39006 B15360.148;41082 B15360.152;45194 B15360.131;45275 B15360.153;41276 B15360.142;4174\
    1 B15360.111;45469 B15360.132;45575 B15360.154;45632 B15360.149;45694 B15360.158;45902 B15360.\
    135;45986 B15360.118;45820 B15360.144;46049 B15360.159;46109 B15360.136;46168 B15360.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3965) 1048576, degreeTerms% "13214 1;13216 \
    -1;26822 -1;28872 -1;31804 -1;33771 -1;32796 -1;35403 -1;39051 -1;39717 -1;38205 -1;38687 \
    -1;39972 -1;40526 -1;43986 -1;44118 -1;44416 -1;44533 -1;39006 -1;41082 -1;45194 -1;45275 \
    -1;41276 -1;41741 -1;45469 -1;45575 -1;45632 -1;45694 -1;45902 -1;45986 -1;45820 -1;46049 \
    -1;46109 -1;46168 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13214 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-533203) 67108864, degreeTerms% "13214 1;13215 -\
    1;30902 -1;32480 -1;43869 -1;44872 -1;32963 -1;35541 -1;44931 -1;45019 -1;39006 -2;41082 -2;45\
    194 -2;45275 -2;41276 -2;41741 -2;45469 -2;45575 -2;45632 -1;45694 -1;45902 -1;45986 -1;45820 \
    -1;46049 -1;46109 -1;46168 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13215 B15360.88;30902 B15360.150;32480 B15360.105;43869 B15360.129;44872 B15360.163;32963 B153\
    60.141;35541 B15360.107;44931 B15360.162;45019 B15360.108;39006 B15360.148;41082 B15360.152;45\
    194 B15360.131;45275 B15360.153;41276 B15360.142;41741 B15360.111;45469 B15360.132;45575 B1536\
    0.154;39006 B15360.151;41082 B15360.155;45194 B15360.133;45275 B15360.156;41276 B15360.143;417\
    41 B15360.115;45469 B15360.134;45575 B15360.157;45632 B15360.149;45694 B15360.158;45902 B15360\
    .135;45986 B15360.118;45820 B15360.144;46049 B15360.159;46109 B15360.136;46168 B15360.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13220 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-795669) 67108864, degreeTerms% "13220 1;13226 -\
    1;22450 -1;23884 -1;25534 -1;33034 -1;28868 -1;33772 -1;35399 -1;39718 -1;28873 -1;33775 -1;35\
    401 -1;39720 -1;38689 -1;40528 -1;44119 -1;44535 -1;32482 -1;44869 -1;35539 -1;45015 -1;41076 \
    -1;45268 -1;41734 -1;45567 -1;41078 -1;45270 -1;41737 -1;45570 -1;45691 -1;45987 -1;46046 -1;4\
    6169 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13226 B15360.88;22450 B15360.89;23884 B15360.90;25534 B15360.91;33034 B15360.92;28868 B15360.9\
    3;33772 B15360.94;35399 B15360.95;39718 B15360.96;28873 B15360.97;33775 B15360.98;35401 B15360\
    .99;39720 B15360.100;38689 B15360.101;40528 B15360.102;44119 B15360.103;44535 B15360.104;3248\
    2 B15360.105;44869 B15360.163;35539 B15360.107;45015 B15360.108;41076 B15360.152;45268 B15360.\
    153;41734 B15360.111;45567 B15360.154;41078 B15360.155;45270 B15360.156;41737 B15360.115;4557\
    0 B15360.157;45691 B15360.158;45987 B15360.118;46046 B15360.159;46169 B15360.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13220 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-725299) 67108864, degreeTerms% "13220 1;13225 -\
    1;23313 -1;23884 -1;31717 -1;33034 -1;31822 -1;33772 -1;39052 -1;39718 -1;31825 -1;33775 -1;39\
    054 -1;39720 -1;39989 -1;40528 -1;44418 -1;44535 -1;43910 -1;44869 -1;44927 -1;45015 -1;45188 \
    -1;45268 -1;45461 -1;45567 -1;45192 -1;45270 -1;45464 -1;45570 -1;45903 -1;45987 -1;46110 -1;4\
    6169 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13225 B15360.88;23313 B15360.121;23884 B15360.90;31717 B15360.164;33034 B15360.92;31822 B\
      15360.123;33772 B15360.94;39052 B15360.124;39718 B15360.96;31825 B15360.125;33775 B15360\
      .98;39054 B15360.126;39720 B15360.100;39989 B15360.127;40528 B15360.102;44418 B15360.128\
      \x3b44535 B15360.104;43910 B15360.129;44869 B15360.163;44927 B15360.162;45015 B15360.108\
      \x3b45188 B15360.131;45268 B15360.153;45461 B15360.132;45567 B15360.154;45192 B15360.133\
      \x3b45270 B15360.156;45464 B15360.134;45570 B15360.157;45903 B15360.135;45987 B15360.118\
      \x3b46110 B15360.136;46169 B15360.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13220 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-318015) 33554432, degreeTerms% "13220 1;13\
    224 -1;24366 -1;25534 -1;31717 -1;33034 -1;32775 -1;35399 -1;39052 -1;39718 -1;32788 -1;35\
    401 -1;39054 -1;39720 -1;43987 -1;44119 -1;44418 -1;44535 -1;32959 -1;35539 -1;44927 -1;45\
    015 -1;41265 -1;41734 -1;45461 -1;45567 -1;41268 -1;41737 -1;45464 -1;45570 -1;45814 -1;46\
    046 -1;46110 -1;46169 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13224 B15360.88;24366 B15360.137;25534 B15360.91;31717 B15360.164;33034 B15360.92;32775 B\
      15360.138;35399 B15360.95;39052 B15360.124;39718 B15360.96;32788 B15360.139;35401 B15360\
      .99;39054 B15360.126;39720 B15360.100;43987 B15360.140;44119 B15360.103;44418 B15360.128\
      \x3b44535 B15360.104;32959 B15360.141;35539 B15360.107;44927 B15360.162;45015 B15360.108\
      \x3b41265 B15360.142;41734 B15360.111;45461 B15360.132;45567 B15360.154;41268 B15360.143\
      \x3b41737 B15360.115;45464 B15360.134;45570 B15360.157;45814 B15360.144;46046 B15360.159\
      \x3b46110 B15360.136;46169 B15360.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13220 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-140897) 16777216, degreeTerms% "13220 1;13\
    223 -1;26788 -1;28868 -1;31822 -1;33772 -1;32775 -1;35399 -1;39052 -1;39718 -1;38207 -1;38\
    689 -1;39989 -1;40528 -1;43987 -1;44119 -1;44418 -1;44535 -1;38972 -1;41076 -1;45188 -1;45\
    268 -1;41265 -1;41734 -1;45461 -1;45567 -1;45629 -1;45691 -1;45903 -1;45987 -1;45814 -1;46\
    046 -1;46110 -1;46169 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13223 B15360.88;26788 B15360.146;28868 B15360.93;31822 B15360.123;33772 B15360.94;32775 B\
      15360.138;35399 B15360.95;39052 B15360.124;39718 B15360.96;38207 B15360.147;38689 B15360\
      .101;39989 B15360.127;40528 B15360.102;43987 B15360.140;44119 B15360.103;44418 B15360.12\
      8;44535 B15360.104;38972 B15360.148;41076 B15360.152;45188 B15360.131;45268 B15360.153;4\
      1265 B15360.142;41734 B15360.111;45461 B15360.132;45567 B15360.154;45629 B15360.149;4569\
      1 B15360.158;45903 B15360.135;45987 B15360.118;45814 B15360.144;46046 B15360.159;46110 B\
      15360.136;46169 B15360.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13220 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-896001) 67108864, degreeTerms% "13220 1;13\
    222 -1;26823 -1;28873 -1;31825 -1;33775 -1;32788 -1;35401 -1;39054 -1;39720 -1;38207 -1;38\
    689 -1;39989 -1;40528 -1;43987 -1;44119 -1;44418 -1;44535 -1;39021 -1;41078 -1;45192 -1;45\
    270 -1;41268 -1;41737 -1;45464 -1;45570 -1;45629 -1;45691 -1;45903 -1;45987 -1;45814 -1;46\
    046 -1;46110 -1;46169 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13222 B15360.88;26823 B15360.161;28873 B15360.97;31825 B15360.125;33775 B15360.98;32788 B15360\
    .139;35401 B15360.99;39054 B15360.126;39720 B15360.100;38207 B15360.147;38689 B15360.101;3998\
    9 B15360.127;40528 B15360.102;43987 B15360.140;44119 B15360.103;44418 B15360.128;44535 B15360.\
    104;39021 B15360.151;41078 B15360.155;45192 B15360.133;45270 B15360.156;41268 B15360.143;4173\
    7 B15360.115;45464 B15360.134;45570 B15360.157;45629 B15360.149;45691 B15360.158;45903 B15360.\
    135;45987 B15360.118;45814 B15360.144;46046 B15360.159;46110 B15360.136;46169 B15360.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13220 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-573737) 33554432, degreeTerms% "13220 1;13\
    221 -1;30918 -1;32482 -1;43910 -1;44869 -1;32959 -1;35539 -1;44927 -1;45015 -1;38972 -1;41\
    076 -1;45188 -1;45268 -1;41265 -1;41734 -1;45461 -1;45567 -1;39021 -1;41078 -1;45192 -1;45\
    270 -1;41268 -1;41737 -1;45464 -1;45570 -1;45629 -1;45691 -1;45903 -1;45987 -1;45814 -1;46\
    046 -1;46110 -1;46169 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13221 B15360.88;30918 B15360.150;32482 B15360.105;43910 B15360.129;44869 B15360.163;32959 B153\
    60.141;35539 B15360.107;44927 B15360.162;45015 B15360.108;38972 B15360.148;41076 B15360.152;45\
    188 B15360.131;45268 B15360.153;41265 B15360.142;41734 B15360.111;45461 B15360.132;45567 B1536\
    0.154;39021 B15360.151;41078 B15360.155;45192 B15360.133;45270 B15360.156;41268 B15360.143;417\
    37 B15360.115;45464 B15360.134;45570 B15360.157;45629 B15360.149;45691 B15360.158;45903 B15360\
    .135;45987 B15360.118;45814 B15360.144;46046 B15360.159;46110 B15360.136;46169 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13227 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1089175) 67108864, degreeTerms% "13227 1;1\
    3232 -1;22451 -1;23885 -1;25537 -1;33036 -1;28869 -2;33773 -2;35402 -2;39722 -2;38688 -1;4\
    0527 -1;44120 -1;44537 -1;32484 -1;44871 -1;35542 -1;45017 -1;41080 -2;45272 -2;41739 -2;4\
    5572 -2;45696 -1;45988 -1;46051 -1;46170 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13232 B15360.88;22451 B15360.89;23885 B15360.90;25537 B15360.91;33036 B15360.92;28869 B15360.9\
    3;33773 B15360.94;35402 B15360.95;39722 B15360.96;28869 B15360.97;33773 B15360.98;35402 B15360\
    .99;39722 B15360.100;38688 B15360.101;40527 B15360.102;44120 B15360.103;44537 B15360.104;3248\
    4 B15360.105;44871 B15360.163;35542 B15360.107;45017 B15360.108;41080 B15360.152;45272 B15360.\
    153;41739 B15360.111;45572 B15360.154;41080 B15360.155;45272 B15360.156;41739 B15360.115;4557\
    2 B15360.157;45696 B15360.158;45988 B15360.118;46051 B15360.159;46170 B15360.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13227 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-734431) 67108864, degreeTerms% "13227 1;13231 \
    -1;23314 -1;23885 -1;31719 -1;33036 -1;31823 -2;33773 -2;39056 -2;39722 -2;39988 -1;40527 -1;4\
    4420 -1;44537 -1;43911 -1;44871 -1;44930 -1;45017 -1;45190 -2;45272 -2;45466 -2;45572 -2;4590\
    4 -1;45988 -1;46111 -1;46170 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13231 B15360.88;23314 B15360.121;23885 B15360.90;31719 B15360.122;33036 B15360.92;31823 B\
      15360.123;33773 B15360.94;39056 B15360.124;39722 B15360.96;31823 B15360.125;33773 B15360\
      .98;39056 B15360.126;39722 B15360.100;39988 B15360.127;40527 B15360.102;44420 B15360.128\
      \x3b44537 B15360.104;43911 B15360.129;44871 B15360.163;44930 B15360.130;45017 B15360.108\
      \x3b45190 B15360.131;45272 B15360.153;45466 B15360.132;45572 B15360.154;45190 B15360.133\
      \x3b45272 B15360.156;45466 B15360.134;45572 B15360.157;45904 B15360.135;45988 B15360.118\
      \x3b46111 B15360.136;46170 B15360.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15488
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15504


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13227 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-692419) 67108864, degreeTerms% "13227 1;13230 -\
    1;24372 -1;25537 -1;31719 -1;33036 -1;32791 -2;35402 -2;39056 -2;39722 -2;43989 -1;44120 -1;44\
    420 -1;44537 -1;32967 -1;35542 -1;44930 -1;45017 -1;41274 -2;41739 -2;45466 -2;45572 -2;45822 \
    -1;46051 -1;46111 -1;46170 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13230 B15360.88;24372 B15360.137;25537 B15360.91;31719 B15360.122;33036 B15360.92;32791 B\
      15360.138;35402 B15360.95;39056 B15360.124;39722 B15360.96;32791 B15360.139;35402 B15360\
      .99;39056 B15360.126;39722 B15360.100;43989 B15360.140;44120 B15360.103;44420 B15360.128\
      \x3b44537 B15360.104;32967 B15360.141;35542 B15360.107;44930 B15360.130;45017 B15360.108\
      \x3b41274 B15360.142;41739 B15360.111;45466 B15360.132;45572 B15360.154;41274 B15360.143\
      \x3b41739 B15360.115;45466 B15360.134;45572 B15360.157;45822 B15360.144;46051 B15360.159\
      \x3b46111 B15360.136;46170 B15360.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13227 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-156311) 8388608, degreeTerms% "13227 1;1322\
    9 -1;26797 -1;28869 -1;31823 -1;33773 -1;32791 -1;35402 -1;39056 -1;39722 -1;38206 -1;3868\
    8 -1;39988 -1;40527 -1;43989 -1;44120 -1;44420 -1;44537 -1;38982 -1;41080 -1;45190 -1;4527\
    2 -1;41274 -1;41739 -1;45466 -1;45572 -1;45634 -1;45696 -1;45904 -1;45988 -1;45822 -1;4605\
    1 -1;46111 -1;46170 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13229 B15360.145;26797 B15360.146;28869 B15360.93;31823 B15360.123;33773 B15360.94;32791 B1536\
    0.138;35402 B15360.95;39056 B15360.124;39722 B15360.96;38206 B15360.147;38688 B15360.101;3998\
    8 B15360.127;40527 B15360.102;43989 B15360.140;44120 B15360.103;44420 B15360.128;44537 B15360.\
    104;38982 B15360.148;41080 B15360.152;45190 B15360.131;45272 B15360.153;41274 B15360.142;4173\
    9 B15360.111;45466 B15360.132;45572 B15360.154;45634 B15360.149;45696 B15360.158;45904 B15360.\
    135;45988 B15360.118;45822 B15360.144;46051 B15360.159;46111 B15360.136;46170 B15360.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-156311) 8388608, degreeTerms% "13227 1;1322\
    9 -1;26797 -1;28869 -1;31823 -1;33773 -1;32791 -1;35402 -1;39056 -1;39722 -1;38206 -1;3868\
    8 -1;39988 -1;40527 -1;43989 -1;44120 -1;44420 -1;44537 -1;38982 -1;41080 -1;45190 -1;4527\
    2 -1;41274 -1;41739 -1;45466 -1;45572 -1;45634 -1;45696 -1;45904 -1;45988 -1;45822 -1;4605\
    1 -1;46111 -1;46170 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13227 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1244435) 67108864, degreeTerms% "13227 1;13228 \
    -1;30920 -1;32484 -1;43911 -1;44871 -1;32967 -1;35542 -1;44930 -1;45017 -1;38982 -2;41080 -2;4\
    5190 -2;45272 -2;41274 -2;41739 -2;45466 -2;45572 -2;45634 -1;45696 -1;45904 -1;45988 -1;4582\
    2 -1;46051 -1;46111 -1;46170 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13228 B15360.88;30920 B15360.150;32484 B15360.105;43911 B15360.129;44871 B15360.163;32967 B153\
    60.141;35542 B15360.107;44930 B15360.130;45017 B15360.108;38982 B15360.148;41080 B15360.152;45\
    190 B15360.131;45272 B15360.153;41274 B15360.142;41739 B15360.111;45466 B15360.132;45572 B1536\
    0.154;38982 B15360.151;41080 B15360.155;45190 B15360.133;45272 B15360.156;41274 B15360.143;417\
    39 B15360.115;45466 B15360.134;45572 B15360.157;45634 B15360.149;45696 B15360.158;45904 B15360\
    .135;45988 B15360.118;45822 B15360.144;46051 B15360.159;46111 B15360.136;46170 B15360.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13233 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-708503) 33554432, degreeTerms% "13233 1;13239 -\
    1;22452 -1;23886 -1;25547 -1;33037 -1;28841 -1;33753 -1;35404 -1;39723 -1;28874 -1;33776 -1;35\
    428 -1;39746 -1;38671 -1;40512 -1;44121 -1;44538 -1;32485 -1;44874 -1;35550 -1;45020 -1;41070 \
    -1;45262 -1;41742 -1;45576 -1;41100 -1;45276 -1;41788 -1;45589 -1;45706 -1;45989 -1;46062 -1;4\
    6171 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13239 B15360.88;22452 B15360.89;23886 B15360.90;25547 B15360.91;33037 B15360.92;28841 B15360.9\
    3;33753 B15360.94;35404 B15360.95;39723 B15360.96;28874 B15360.97;33776 B15360.98;35428 B15360\
    .99;39746 B15360.100;38671 B15360.101;40512 B15360.102;44121 B15360.103;44538 B15360.104;3248\
    5 B15360.105;44874 B15360.163;35550 B15360.107;45020 B15360.108;41070 B15360.109;45262 B15360.\
    160;41742 B15360.111;45576 B15360.154;41100 B15360.155;45276 B15360.114;41788 B15360.115;4558\
    9 B15360.116;45706 B15360.158;45989 B15360.118;46062 B15360.159;46171 B15360.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13233 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-842527) 33554432, degreeTerms% "13233 1;13238 -\
    1;23315 -1;23886 -1;31720 -1;33037 -1;31811 -1;33753 -1;39057 -1;39723 -1;31826 -1;33776 -1;39\
    068 -1;39746 -1;39977 -1;40512 -1;44421 -1;44538 -1;43912 -1;44874 -1;44933 -1;45020 -1;45171 \
    -1;45262 -1;45470 -1;45576 -1;45217 -1;45276 -1;45506 -1;45589 -1;45905 -1;45989 -1;46112 -1;4\
    6171 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13238 B15360.88;23315 B15360.121;23886 B15360.90;31720 B15360.122;33037 B15360.92;31811 B\
      15360.123;33753 B15360.94;39057 B15360.124;39723 B15360.96;31826 B15360.125;33776 B15360\
      .98;39068 B15360.126;39746 B15360.100;39977 B15360.127;40512 B15360.102;44421 B15360.128\
      \x3b44538 B15360.104;43912 B15360.129;44874 B15360.163;44933 B15360.130;45020 B15360.108\
      \x3b45171 B15360.131;45262 B15360.160;45470 B15360.132;45576 B15360.154;45217 B15360.133\
      \x3b45276 B15360.114;45506 B15360.134;45589 B15360.116;45905 B15360.135;45989 B15360.118\
      \x3b46112 B15360.136;46171 B15360.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13233 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-650503) 33554432, degreeTerms% "13233 1;13237 -\
    1;24401 -1;25547 -1;31720 -1;33037 -1;32824 -1;35404 -1;39057 -1;39723 -1;32849 -1;35428 -1;39\
    068 -1;39746 -1;43991 -1;44121 -1;44421 -1;44538 -1;33009 -1;35550 -1;44933 -1;45020 -1;41319 \
    -1;41742 -1;45470 -1;45576 -1;41340 -1;41788 -1;45506 -1;45589 -1;45860 -1;46062 -1;46112 -1;4\
    6171 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13237 B15360.88;24401 B15360.137;25547 B15360.91;31720 B15360.122;33037 B15360.92;32824 B\
      15360.138;35404 B15360.95;39057 B15360.124;39723 B15360.96;32849 B15360.139;35428 B15360\
      .99;39068 B15360.126;39746 B15360.100;43991 B15360.140;44121 B15360.103;44421 B15360.128\
      \x3b44538 B15360.104;33009 B15360.141;35550 B15360.107;44933 B15360.130;45020 B15360.108\
      \x3b41319 B15360.142;41742 B15360.111;45470 B15360.132;45576 B15360.154;41340 B15360.143\
      \x3b41788 B15360.115;45506 B15360.134;45589 B15360.116;45860 B15360.144;46062 B15360.159\
      \x3b46112 B15360.136;46171 B15360.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13233 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1243145) 67108864, degreeTerms% "13233 1;13\
    236 -1;26773 -1;28841 -1;31811 -1;33753 -1;32824 -1;35404 -1;39057 -1;39723 -1;38191 -1;38\
    671 -1;39977 -1;40512 -1;43991 -1;44121 -1;44421 -1;44538 -1;38954 -1;41070 -1;45171 -1;45\
    262 -1;41319 -1;41742 -1;45470 -1;45576 -1;45644 -1;45706 -1;45905 -1;45989 -1;45860 -1;46\
    062 -1;46112 -1;46171 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13236 B15360.88;26773 B15360.146;28841 B15360.93;31811 B15360.123;33753 B15360.94;32824 B\
      15360.138;35404 B15360.95;39057 B15360.124;39723 B15360.96;38191 B15360.147;38671 B15360\
      .101;39977 B15360.127;40512 B15360.102;43991 B15360.140;44121 B15360.103;44421 B15360.12\
      8;44538 B15360.104;38954 B15360.148;41070 B15360.109;45171 B15360.131;45262 B15360.160;4\
      1319 B15360.142;41742 B15360.111;45470 B15360.132;45576 B15360.154;45644 B15360.149;4570\
      6 B15360.158;45905 B15360.135;45989 B15360.118;45860 B15360.144;46062 B15360.159;46112 B\
      15360.136;46171 B15360.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13233 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-701767) 33554432, degreeTerms% "13233 1;13235 -\
    1;26824 -1;28874 -1;31826 -1;33776 -1;32849 -1;35428 -1;39068 -1;39746 -1;38191 -1;38671 -1;39\
    977 -1;40512 -1;43991 -1;44121 -1;44421 -1;44538 -1;39026 -1;41100 -1;45217 -1;45276 -1;41340 \
    -1;41788 -1;45506 -1;45589 -1;45644 -1;45706 -1;45905 -1;45989 -1;45860 -1;46062 -1;46112 -1;4\
    6171 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13235 B15360.88;26824 B15360.161;28874 B15360.97;31826 B15360.125;33776 B15360.98;32849 B15360\
    .139;35428 B15360.99;39068 B15360.126;39746 B15360.100;38191 B15360.147;38671 B15360.101;3997\
    7 B15360.127;40512 B15360.102;43991 B15360.140;44121 B15360.103;44421 B15360.128;44538 B15360.\
    104;39026 B15360.151;41100 B15360.155;45217 B15360.133;45276 B15360.114;41340 B15360.143;4178\
    8 B15360.115;45506 B15360.134;45589 B15360.116;45644 B15360.149;45706 B15360.158;45905 B15360.\
    135;45989 B15360.118;45860 B15360.144;46062 B15360.159;46112 B15360.136;46171 B15360.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13233 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-632177) 33554432, degreeTerms% "13233 1;13234 -\
    1;30921 -1;32485 -1;43912 -1;44874 -1;33009 -1;35550 -1;44933 -1;45020 -1;38954 -1;41070 -1;45\
    171 -1;45262 -1;41319 -1;41742 -1;45470 -1;45576 -1;39026 -1;41100 -1;45217 -1;45276 -1;41340 \
    -1;41788 -1;45506 -1;45589 -1;45644 -1;45706 -1;45905 -1;45989 -1;45860 -1;46062 -1;46112 -1;4\
    6171 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13234 B15360.88;30921 B15360.150;32485 B15360.105;43912 B15360.129;44874 B15360.163;33009 B153\
    60.141;35550 B15360.107;44933 B15360.130;45020 B15360.108;38954 B15360.148;41070 B15360.109;45\
    171 B15360.131;45262 B15360.160;41319 B15360.142;41742 B15360.111;45470 B15360.132;45576 B1536\
    0.154;39026 B15360.151;41100 B15360.155;45217 B15360.133;45276 B15360.114;41340 B15360.143;417\
    88 B15360.115;45506 B15360.134;45589 B15360.116;45644 B15360.149;45706 B15360.158;45905 B15360\
    .135;45989 B15360.118;45860 B15360.144;46062 B15360.159;46112 B15360.136;46171 B15360.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13240 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2114267) 67108864, degreeTerms% "13240 1;1\
    3245 -1;22453 -1;23887 -1;25548 -1;33038 -1;28844 -2;33755 -2;35407 -2;39725 -2;38672 -1;4\
    0513 -1;44122 -1;44539 -1;32486 -1;44876 -1;35551 -1;45023 -1;41075 -2;45267 -2;41746 -2;4\
    5579 -2;45707 -1;45990 -1;46063 -1;46172 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13245 B15360.88;22453 B15360.89;23887 B15360.90;25548 B15360.91;33038 B15360.92;28844 B15360.9\
    3;33755 B15360.94;35407 B15360.95;39725 B15360.96;28844 B15360.97;33755 B15360.98;35407 B15360\
    .99;39725 B15360.100;38672 B15360.101;40513 B15360.102;44122 B15360.103;44539 B15360.104;3248\
    6 B15360.105;44876 B15360.163;35551 B15360.107;45023 B15360.108;41075 B15360.109;45267 B15360.\
    160;41746 B15360.111;45579 B15360.154;41075 B15360.113;45267 B15360.165;41746 B15360.115;4557\
    9 B15360.157;45707 B15360.158;45990 B15360.118;46063 B15360.159;46172 B15360.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13240 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2131309) 67108864, degreeTerms% "13240 1;1\
    3244 -1;23316 -1;23887 -1;31721 -1;33038 -1;31813 -2;33755 -2;39058 -2;39725 -2;39978 -1;4\
    0513 -1;44422 -1;44539 -1;43913 -1;44876 -1;44936 -1;45023 -1;45175 -2;45267 -2;45473 -2;4\
    5579 -2;45906 -1;45990 -1;46113 -1;46172 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13244 B15360.88;23316 B15360.121;23887 B15360.90;31721 B15360.122;33038 B15360.92;31813 B\
      15360.123;33755 B15360.94;39058 B15360.124;39725 B15360.96;31813 B15360.125;33755 B15360\
      .98;39058 B15360.126;39725 B15360.100;39978 B15360.127;40513 B15360.102;44422 B15360.128\
      \x3b44539 B15360.104;43913 B15360.129;44876 B15360.163;44936 B15360.130;45023 B15360.108\
      \x3b45175 B15360.131;45267 B15360.160;45473 B15360.132;45579 B15360.154;45175 B15360.133\
      \x3b45267 B15360.165;45473 B15360.134;45579 B15360.157;45906 B15360.135;45990 B15360.118\
      \x3b46113 B15360.136;46172 B15360.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13240 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-452849) 16777216, degreeTerms% "13240 1;13243 \
    -1;24402 -1;25548 -1;31721 -1;33038 -1;32829 -2;35407 -2;39058 -2;39725 -2;43992 -1;44122 -1;4\
    4422 -1;44539 -1;33010 -1;35551 -1;44936 -1;45023 -1;41322 -2;41746 -2;45473 -2;45579 -2;4586\
    1 -1;46063 -1;46113 -1;46172 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13243 B15360.88;24402 B15360.137;25548 B15360.91;31721 B15360.122;33038 B15360.92;32829 B\
      15360.138;35407 B15360.95;39058 B15360.124;39725 B15360.96;32829 B15360.139;35407 B15360\
      .99;39058 B15360.126;39725 B15360.100;43992 B15360.140;44122 B15360.103;44422 B15360.128\
      \x3b44539 B15360.104;33010 B15360.141;35551 B15360.107;44936 B15360.130;45023 B15360.108\
      \x3b41322 B15360.142;41746 B15360.111;45473 B15360.132;45579 B15360.154;41322 B15360.143\
      \x3b41746 B15360.115;45473 B15360.134;45579 B15360.157;45861 B15360.144;46063 B15360.159\
      \x3b46113 B15360.136;46172 B15360.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13240 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1540505) 67108864, degreeTerms% "13240 1;1\
    3242 -1;26779 -1;28844 -1;31813 -1;33755 -1;32829 -1;35407 -1;39058 -1;39725 -1;38192 -1;3\
    8672 -1;39978 -1;40513 -1;43992 -1;44122 -1;44422 -1;44539 -1;38963 -1;41075 -1;45175 -1;4\
    5267 -1;41322 -1;41746 -1;45473 -1;45579 -1;45645 -1;45707 -1;45906 -1;45990 -1;45861 -1;4\
    6063 -1;46113 -1;46172 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13242 B15360.145;26779 B15360.146;28844 B15360.93;31813 B15360.123;33755 B15360.94;32829 B1536\
    0.138;35407 B15360.95;39058 B15360.124;39725 B15360.96;38192 B15360.147;38672 B15360.101;3997\
    8 B15360.127;40513 B15360.102;43992 B15360.140;44122 B15360.103;44422 B15360.128;44539 B15360.\
    104;38963 B15360.148;41075 B15360.109;45175 B15360.131;45267 B15360.160;41322 B15360.142;4174\
    6 B15360.111;45473 B15360.132;45579 B15360.154;45645 B15360.149;45707 B15360.158;45906 B15360.\
    135;45990 B15360.118;45861 B15360.144;46063 B15360.159;46113 B15360.136;46172 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1540505) 67108864, degreeTerms% "13240 1;1\
    3242 -1;26779 -1;28844 -1;31813 -1;33755 -1;32829 -1;35407 -1;39058 -1;39725 -1;38192 -1;3\
    8672 -1;39978 -1;40513 -1;43992 -1;44122 -1;44422 -1;44539 -1;38963 -1;41075 -1;45175 -1;4\
    5267 -1;41322 -1;41746 -1;45473 -1;45579 -1;45645 -1;45707 -1;45906 -1;45990 -1;45861 -1;4\
    6063 -1;46113 -1;46172 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13240 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-218847) 8388608, degreeTerms% "13240 1;13241 -\
    1;30922 -1;32486 -1;43913 -1;44876 -1;33010 -1;35551 -1;44936 -1;45023 -1;38963 -2;41075 -2;45\
    175 -2;45267 -2;41322 -2;41746 -2;45473 -2;45579 -2;45645 -1;45707 -1;45906 -1;45990 -1;45861 \
    -1;46063 -1;46113 -1;46172 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13241 B15360.88;30922 B15360.150;32486 B15360.105;43913 B15360.129;44876 B15360.163;33010 B153\
    60.141;35551 B15360.107;44936 B15360.130;45023 B15360.108;38963 B15360.148;41075 B15360.109;45\
    175 B15360.131;45267 B15360.160;41322 B15360.142;41746 B15360.111;45473 B15360.132;45579 B1536\
    0.154;38963 B15360.151;41075 B15360.113;45175 B15360.133;45267 B15360.165;41322 B15360.143;417\
    46 B15360.115;45473 B15360.134;45579 B15360.157;45645 B15360.149;45707 B15360.158;45906 B15360\
    .135;45990 B15360.118;45861 B15360.144;46063 B15360.159;46113 B15360.136;46172 B15360.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15504
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15520


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13246 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-343823) 67108864, degreeTerms% "13246 1;13252 -\
    1;22454 -1;23888 -1;25549 -1;33040 -1;28845 -1;33757 -1;35406 -1;39726 -1;28875 -1;33778 -1;35\
    422 -1;39747 -1;38675 -1;40515 -1;44123 -1;44540 -1;32468 -1;44875 -1;35544 -1;45022 -1;41072 \
    -1;45266 -1;41743 -1;45578 -1;41085 -1;45277 -1;41758 -1;45590 -1;45698 -1;45991 -1;46053 -1;4\
    6173 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13252 B15360.88;22454 B15360.89;23888 B15360.90;25549 B15360.91;33040 B15360.92;28845 B15360.9\
    3;33757 B15360.94;35406 B15360.95;39726 B15360.96;28875 B15360.97;33778 B15360.98;35422 B15360\
    .99;39747 B15360.100;38675 B15360.101;40515 B15360.102;44123 B15360.103;44540 B15360.104;3246\
    8 B15360.105;44875 B15360.106;35544 B15360.107;45022 B15360.108;41072 B15360.109;45266 B15360.\
    160;41743 B15360.111;45578 B15360.154;41085 B15360.155;45277 B15360.165;41758 B15360.115;4559\
    0 B15360.157;45698 B15360.158;45991 B15360.118;46053 B15360.159;46173 B15360.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13246 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-418917) 33554432, degreeTerms% "13246 1;13251 -\
    1;23317 -1;23888 -1;31722 -1;33040 -1;31814 -1;33757 -1;39059 -1;39726 -1;31827 -1;33778 -1;39\
    069 -1;39747 -1;39980 -1;40515 -1;44423 -1;44540 -1;43900 -1;44875 -1;44935 -1;45022 -1;45174 \
    -1;45266 -1;45472 -1;45578 -1;45208 -1;45277 -1;45496 -1;45590 -1;45907 -1;45991 -1;46114 -1;4\
    6173 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13251 B15360.88;23317 B15360.121;23888 B15360.90;31722 B15360.122;33040 B15360.92;31814 B\
      15360.123;33757 B15360.94;39059 B15360.124;39726 B15360.96;31827 B15360.125;33778 B15360\
      .98;39069 B15360.126;39747 B15360.100;39980 B15360.127;40515 B15360.102;44423 B15360.128\
      \x3b44540 B15360.104;43900 B15360.129;44875 B15360.106;44935 B15360.130;45022 B15360.108\
      \x3b45174 B15360.131;45266 B15360.160;45472 B15360.132;45578 B15360.154;45208 B15360.133\
      \x3b45277 B15360.165;45496 B15360.134;45590 B15360.157;45907 B15360.135;45991 B15360.118\
      \x3b46114 B15360.136;46173 B15360.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13246 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-314587) 67108864, degreeTerms% "13246 1;13250 -\
    1;24403 -1;25549 -1;31722 -1;33040 -1;32828 -1;35406 -1;39059 -1;39726 -1;32847 -1;35422 -1;39\
    069 -1;39747 -1;43993 -1;44123 -1;44423 -1;44540 -1;32997 -1;35544 -1;44935 -1;45022 -1;41320 \
    -1;41743 -1;45472 -1;45578 -1;41329 -1;41758 -1;45496 -1;45590 -1;45854 -1;46053 -1;46114 -1;4\
    6173 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13250 B15360.88;24403 B15360.137;25549 B15360.91;31722 B15360.122;33040 B15360.92;32828 B\
      15360.138;35406 B15360.95;39059 B15360.124;39726 B15360.96;32847 B15360.139;35422 B15360\
      .99;39069 B15360.126;39747 B15360.100;43993 B15360.140;44123 B15360.103;44423 B15360.128\
      \x3b44540 B15360.104;32997 B15360.141;35544 B15360.107;44935 B15360.130;45022 B15360.108\
      \x3b41320 B15360.142;41743 B15360.111;45472 B15360.132;45578 B15360.154;41329 B15360.143\
      \x3b41758 B15360.115;45496 B15360.134;45590 B15360.157;45854 B15360.144;46053 B15360.159\
      \x3b46114 B15360.136;46173 B15360.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13246 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-292485) 33554432, degreeTerms% "13246 1;13249 -\
    1;26780 -1;28845 -1;31814 -1;33757 -1;32828 -1;35406 -1;39059 -1;39726 -1;38194 -1;38675 -1;39\
    980 -1;40515 -1;43993 -1;44123 -1;44423 -1;44540 -1;38958 -1;41072 -1;45174 -1;45266 -1;41320 \
    -1;41743 -1;45472 -1;45578 -1;45636 -1;45698 -1;45907 -1;45991 -1;45854 -1;46053 -1;46114 -1;4\
    6173 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13249 B15360.88;26780 B15360.146;28845 B15360.93;31814 B15360.123;33757 B15360.94;32828 B\
      15360.138;35406 B15360.95;39059 B15360.124;39726 B15360.96;38194 B15360.147;38675 B15360\
      .101;39980 B15360.127;40515 B15360.102;43993 B15360.140;44123 B15360.103;44423 B15360.12\
      8;44540 B15360.104;38958 B15360.148;41072 B15360.109;45174 B15360.131;45266 B15360.160;4\
      1320 B15360.142;41743 B15360.111;45472 B15360.132;45578 B15360.154;45636 B15360.149;4569\
      8 B15360.158;45907 B15360.135;45991 B15360.118;45854 B15360.144;46053 B15360.159;46114 B\
      15360.136;46173 B15360.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13246 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-235333) 16777216, degreeTerms% "13246 1;13248 -\
    1;26825 -1;28875 -1;31827 -1;33778 -1;32847 -1;35422 -1;39069 -1;39747 -1;38194 -1;38675 -1;39\
    980 -1;40515 -1;43993 -1;44123 -1;44423 -1;44540 -1;39001 -1;41085 -1;45208 -1;45277 -1;41329 \
    -1;41758 -1;45496 -1;45590 -1;45636 -1;45698 -1;45907 -1;45991 -1;45854 -1;46053 -1;46114 -1;4\
    6173 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13248 B15360.88;26825 B15360.161;28875 B15360.97;31827 B15360.125;33778 B15360.98;32847 B15360\
    .139;35422 B15360.99;39069 B15360.126;39747 B15360.100;38194 B15360.147;38675 B15360.101;3998\
    0 B15360.127;40515 B15360.102;43993 B15360.140;44123 B15360.103;44423 B15360.128;44540 B15360.\
    104;39001 B15360.151;41085 B15360.155;45208 B15360.133;45277 B15360.165;41329 B15360.143;4175\
    8 B15360.115;45496 B15360.134;45590 B15360.157;45636 B15360.149;45698 B15360.158;45907 B15360.\
    135;45991 B15360.118;45854 B15360.144;46053 B15360.159;46114 B15360.136;46173 B15360.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13246 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-291573) 16777216, degreeTerms% "13246 1;13247 -\
    1;30895 -1;32468 -1;43900 -1;44875 -1;32997 -1;35544 -1;44935 -1;45022 -1;38958 -1;41072 -1;45\
    174 -1;45266 -1;41320 -1;41743 -1;45472 -1;45578 -1;39001 -1;41085 -1;45208 -1;45277 -1;41329 \
    -1;41758 -1;45496 -1;45590 -1;45636 -1;45698 -1;45907 -1;45991 -1;45854 -1;46053 -1;46114 -1;4\
    6173 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13247 B15360.88;30895 B15360.150;32468 B15360.105;43900 B15360.129;44875 B15360.106;32997 B153\
    60.141;35544 B15360.107;44935 B15360.130;45022 B15360.108;38958 B15360.148;41072 B15360.109;45\
    174 B15360.131;45266 B15360.160;41320 B15360.142;41743 B15360.111;45472 B15360.132;45578 B1536\
    0.154;39001 B15360.151;41085 B15360.155;45208 B15360.133;45277 B15360.165;41329 B15360.143;417\
    58 B15360.115;45496 B15360.134;45590 B15360.157;45636 B15360.149;45698 B15360.158;45907 B15360\
    .135;45991 B15360.118;45854 B15360.144;46053 B15360.159;46114 B15360.136;46173 B15360.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13253 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1835213) 67108864, degreeTerms% "13253 1;13\
    259 -1;22456 -1;23889 -1;25551 -1;33041 -1;28850 -1;33758 -1;35409 -1;39727 -1;28880 -1;33\
    779 -1;35431 -1;39748 -1;38676 -1;40516 -1;44124 -1;44541 -1;32493 -1;44878 -1;35555 -1;45\
    025 -1;41079 -1;45271 -1;41749 -1;45582 -1;41102 -1;45279 -1;41791 -1;45595 -1;45710 -1;45\
    996 -1;46067 -1;46177 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13259 B15360.88;22456 B15360.89;23889 B15360.90;25551 B15360.91;33041 B15360.92;28850 B15360.9\
    3;33758 B15360.94;35409 B15360.95;39727 B15360.96;28880 B15360.97;33779 B15360.98;35431 B15360\
    .99;39748 B15360.100;38676 B15360.101;40516 B15360.102;44124 B15360.103;44541 B15360.104;3249\
    3 B15360.105;44878 B15360.163;35555 B15360.107;45025 B15360.108;41079 B15360.109;45271 B15360.\
    160;41749 B15360.111;45582 B15360.154;41102 B15360.155;45279 B15360.114;41791 B15360.115;4559\
    5 B15360.116;45710 B15360.158;45996 B15360.118;46067 B15360.159;46177 B15360.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13253 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-178159) 8388608, degreeTerms% "13253 1;1325\
    8 -1;23293 -1;23889 -1;31705 -1;33041 -1;31784 -1;33758 -1;39060 -1;39727 -1;31786 -1;3377\
    9 -1;39070 -1;39748 -1;39956 -1;40516 -1;44424 -1;44541 -1;43887 -1;44878 -1;44938 -1;4502\
    5 -1;45179 -1;45271 -1;45476 -1;45582 -1;45221 -1;45279 -1;45509 -1;45595 -1;45912 -1;4599\
    6 -1;46118 -1;46177 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13258 B15360.88;23293 B15360.121;23889 B15360.90;31705 B15360.164;33041 B15360.92;31784 B\
      15360.123;33758 B15360.94;39060 B15360.124;39727 B15360.96;31786 B15360.125;33779 B15360\
      .98;39070 B15360.126;39748 B15360.100;39956 B15360.127;40516 B15360.102;44424 B15360.128\
      \x3b44541 B15360.104;43887 B15360.129;44878 B15360.163;44938 B15360.130;45025 B15360.108\
      \x3b45179 B15360.131;45271 B15360.160;45476 B15360.132;45582 B15360.154;45221 B15360.133\
      \x3b45279 B15360.114;45509 B15360.134;45595 B15360.116;45912 B15360.135;45996 B15360.118\
      \x3b46118 B15360.136;46177 B15360.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13253 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-310021) 33554432, degreeTerms% "13253 1;13257 -\
    1;24377 -1;25551 -1;31705 -1;33041 -1;32800 -1;35409 -1;39060 -1;39727 -1;32805 -1;35431 -1;39\
    070 -1;39748 -1;43994 -1;44124 -1;44424 -1;44541 -1;32984 -1;35555 -1;44938 -1;45025 -1;41302 \
    -1;41749 -1;45476 -1;45582 -1;41305 -1;41791 -1;45509 -1;45595 -1;45847 -1;46067 -1;46118 -1;4\
    6177 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13257 B15360.88;24377 B15360.137;25551 B15360.91;31705 B15360.164;33041 B15360.92;32800 B\
      15360.138;35409 B15360.95;39060 B15360.124;39727 B15360.96;32805 B15360.139;35431 B15360\
      .99;39070 B15360.126;39748 B15360.100;43994 B15360.140;44124 B15360.103;44424 B15360.128\
      \x3b44541 B15360.104;32984 B15360.141;35555 B15360.107;44938 B15360.130;45025 B15360.108\
      \x3b41302 B15360.142;41749 B15360.111;45476 B15360.132;45582 B15360.154;41305 B15360.143\
      \x3b41791 B15360.115;45509 B15360.134;45595 B15360.116;45847 B15360.144;46067 B15360.159\
      \x3b46118 B15360.136;46177 B15360.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13253 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-481753) 33554432, degreeTerms% "13253 1;13256 -\
    1;26781 -1;28850 -1;31784 -1;33758 -1;32800 -1;35409 -1;39060 -1;39727 -1;38195 -1;38676 -1;39\
    956 -1;40516 -1;43994 -1;44124 -1;44424 -1;44541 -1;38964 -1;41079 -1;45179 -1;45271 -1;41302 \
    -1;41749 -1;45476 -1;45582 -1;45649 -1;45710 -1;45912 -1;45996 -1;45847 -1;46067 -1;46118 -1;4\
    6177 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13256 B15360.88;26781 B15360.146;28850 B15360.93;31784 B15360.123;33758 B15360.94;32800 B\
      15360.138;35409 B15360.95;39060 B15360.124;39727 B15360.96;38195 B15360.147;38676 B15360\
      .101;39956 B15360.127;40516 B15360.102;43994 B15360.140;44124 B15360.103;44424 B15360.12\
      8;44541 B15360.104;38964 B15360.148;41079 B15360.109;45179 B15360.131;45271 B15360.160;4\
      1302 B15360.142;41749 B15360.111;45476 B15360.132;45582 B15360.154;45649 B15360.149;4571\
      0 B15360.158;45912 B15360.135;45996 B15360.118;45847 B15360.144;46067 B15360.159;46118 B\
      15360.136;46177 B15360.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13253 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-303461) 33554432, degreeTerms% "13253 1;13\
    255 -1;26826 -1;28880 -1;31786 -1;33779 -1;32805 -1;35431 -1;39070 -1;39748 -1;38195 -1;38\
    676 -1;39956 -1;40516 -1;43994 -1;44124 -1;44424 -1;44541 -1;39027 -1;41102 -1;45221 -1;45\
    279 -1;41305 -1;41791 -1;45509 -1;45595 -1;45649 -1;45710 -1;45912 -1;45996 -1;45847 -1;46\
    067 -1;46118 -1;46177 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13255 B15360.88;26826 B15360.161;28880 B15360.97;31786 B15360.125;33779 B15360.98;32805 B15360\
    .139;35431 B15360.99;39070 B15360.126;39748 B15360.100;38195 B15360.147;38676 B15360.101;3995\
    6 B15360.127;40516 B15360.102;43994 B15360.140;44124 B15360.103;44424 B15360.128;44541 B15360.\
    104;39027 B15360.151;41102 B15360.155;45221 B15360.133;45279 B15360.114;41305 B15360.143;4179\
    1 B15360.115;45509 B15360.134;45595 B15360.116;45649 B15360.149;45710 B15360.158;45912 B15360.\
    135;45996 B15360.118;45847 B15360.144;46067 B15360.159;46118 B15360.136;46177 B15360.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13253 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-422531) 67108864, degreeTerms% "13253 1;13\
    254 -1;30926 -1;32493 -1;43887 -1;44878 -1;32984 -1;35555 -1;44938 -1;45025 -1;38964 -1;41\
    079 -1;45179 -1;45271 -1;41302 -1;41749 -1;45476 -1;45582 -1;39027 -1;41102 -1;45221 -1;45\
    279 -1;41305 -1;41791 -1;45509 -1;45595 -1;45649 -1;45710 -1;45912 -1;45996 -1;45847 -1;46\
    067 -1;46118 -1;46177 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13254 B15360.88;30926 B15360.150;32493 B15360.105;43887 B15360.129;44878 B15360.163;32984 B153\
    60.141;35555 B15360.107;44938 B15360.130;45025 B15360.108;38964 B15360.148;41079 B15360.109;45\
    179 B15360.131;45271 B15360.160;41302 B15360.142;41749 B15360.111;45476 B15360.132;45582 B1536\
    0.154;39027 B15360.151;41102 B15360.155;45221 B15360.133;45279 B15360.114;41305 B15360.143;417\
    91 B15360.115;45509 B15360.134;45595 B15360.116;45649 B15360.149;45710 B15360.158;45912 B15360\
    .135;45996 B15360.118;45847 B15360.144;46067 B15360.159;46118 B15360.136;46177 B15360.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13260 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-571297) 33554432, degreeTerms% "13260 1;13\
    266 -1;22457 -1;23890 -1;25555 -1;33043 -1;28851 -1;33760 -1;35412 -1;39729 -1;28881 -1;33\
    781 -1;35436 -1;39750 -1;38677 -1;40517 -1;44125 -1;44542 -1;32489 -1;44881 -1;35556 -1;45\
    029 -1;41081 -1;45274 -1;41754 -1;45588 -1;41104 -1;45280 -1;41796 -1;45596 -1;45711 -1;45\
    997 -1;46068 -1;46178 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13266 B15360.88;22457 B15360.89;23890 B15360.90;25555 B15360.91;33043 B15360.92;28851 B15360.9\
    3;33760 B15360.94;35412 B15360.95;39729 B15360.96;28881 B15360.97;33781 B15360.98;35436 B15360\
    .99;39750 B15360.100;38677 B15360.101;40517 B15360.102;44125 B15360.103;44542 B15360.104;3248\
    9 B15360.105;44881 B15360.163;35556 B15360.107;45029 B15360.108;41081 B15360.109;45274 B15360.\
    160;41754 B15360.111;45588 B15360.154;41104 B15360.113;45280 B15360.114;41796 B15360.115;4559\
    6 B15360.116;45711 B15360.158;45997 B15360.118;46068 B15360.159;46178 B15360.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13260 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-920567) 67108864, degreeTerms% "13260 1;13\
    265 -1;23300 -1;23890 -1;31713 -1;33043 -1;31803 -1;33760 -1;39062 -1;39729 -1;31805 -1;33\
    781 -1;39072 -1;39750 -1;39971 -1;40517 -1;44426 -1;44542 -1;43870 -1;44881 -1;44943 -1;45\
    029 -1;45182 -1;45274 -1;45482 -1;45588 -1;45224 -1;45280 -1;45515 -1;45596 -1;45913 -1;45\
    997 -1;46119 -1;46178 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13265 B15360.88;23300 B15360.121;23890 B15360.90;31713 B15360.164;33043 B15360.92;31803 B\
      15360.123;33760 B15360.94;39062 B15360.124;39729 B15360.96;31805 B15360.125;33781 B15360\
      .98;39072 B15360.126;39750 B15360.100;39971 B15360.127;40517 B15360.102;44426 B15360.128\
      \x3b44542 B15360.104;43870 B15360.129;44881 B15360.163;44943 B15360.130;45029 B15360.108\
      \x3b45182 B15360.131;45274 B15360.160;45482 B15360.132;45588 B15360.154;45224 B15360.133\
      \x3b45280 B15360.114;45515 B15360.134;45596 B15360.116;45913 B15360.135;45997 B15360.118\
      \x3b46119 B15360.136;46178 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13260 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1108995) 67108864, degreeTerms% "13260 1;1\
    3264 -1;24404 -1;25555 -1;31713 -1;33043 -1;32830 -1;35412 -1;39062 -1;39729 -1;32850 -1;3\
    5436 -1;39072 -1;39750 -1;43995 -1;44125 -1;44426 -1;44542 -1;33002 -1;35556 -1;44943 -1;4\
    5029 -1;41326 -1;41754 -1;45482 -1;45588 -1;41344 -1;41796 -1;45515 -1;45596 -1;45864 -1;4\
    6068 -1;46119 -1;46178 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13264 B15360.88;24404 B15360.137;25555 B15360.91;31713 B15360.164;33043 B15360.92;32830 B\
      15360.138;35412 B15360.95;39062 B15360.124;39729 B15360.96;32850 B15360.139;35436 B15360\
      .99;39072 B15360.126;39750 B15360.100;43995 B15360.140;44125 B15360.103;44426 B15360.128\
      \x3b44542 B15360.104;33002 B15360.141;35556 B15360.107;44943 B15360.130;45029 B15360.108\
      \x3b41326 B15360.142;41754 B15360.111;45482 B15360.132;45588 B15360.154;41344 B15360.143\
      \x3b41796 B15360.115;45515 B15360.134;45596 B15360.116;45864 B15360.144;46068 B15360.159\
      \x3b46119 B15360.136;46178 B15360.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13260 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-575361) 67108864, degreeTerms% "13260 1;13\
    263 -1;26782 -1;28851 -1;31803 -1;33760 -1;32830 -1;35412 -1;39062 -1;39729 -1;38196 -1;38\
    677 -1;39971 -1;40517 -1;43995 -1;44125 -1;44426 -1;44542 -1;38959 -1;41081 -1;45182 -1;45\
    274 -1;41326 -1;41754 -1;45482 -1;45588 -1;45651 -1;45711 -1;45913 -1;45997 -1;45864 -1;46\
    068 -1;46119 -1;46178 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13263 B15360.88;26782 B15360.146;28851 B15360.93;31803 B15360.123;33760 B15360.94;32830 B\
      15360.138;35412 B15360.95;39062 B15360.124;39729 B15360.96;38196 B15360.147;38677 B15360\
      .101;39971 B15360.127;40517 B15360.102;43995 B15360.140;44125 B15360.103;44426 B15360.12\
      8;44542 B15360.104;38959 B15360.148;41081 B15360.109;45182 B15360.131;45274 B15360.160;4\
      1326 B15360.142;41754 B15360.111;45482 B15360.132;45588 B15360.154;45651 B15360.149;4571\
      1 B15360.158;45913 B15360.135;45997 B15360.118;45864 B15360.144;46068 B15360.159;46119 B\
      15360.136;46178 B15360.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15520
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15536


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13260 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-518261) 67108864, degreeTerms% "13260 1;13262 -\
    1;26827 -1;28881 -1;31805 -1;33781 -1;32850 -1;35436 -1;39072 -1;39750 -1;38196 -1;38677 -1;39\
    971 -1;40517 -1;43995 -1;44125 -1;44426 -1;44542 -1;39008 -1;41104 -1;45224 -1;45280 -1;41344 \
    -1;41796 -1;45515 -1;45596 -1;45651 -1;45711 -1;45913 -1;45997 -1;45864 -1;46068 -1;46119 -1;4\
    6178 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13262 B15360.88;26827 B15360.161;28881 B15360.97;31805 B15360.125;33781 B15360.98;32850 B15360\
    .139;35436 B15360.99;39072 B15360.126;39750 B15360.100;38196 B15360.147;38677 B15360.101;3997\
    1 B15360.127;40517 B15360.102;43995 B15360.140;44125 B15360.103;44426 B15360.128;44542 B15360.\
    104;39008 B15360.151;41104 B15360.113;45224 B15360.133;45280 B15360.114;41344 B15360.143;4179\
    6 B15360.115;45515 B15360.134;45596 B15360.116;45651 B15360.149;45711 B15360.158;45913 B15360.\
    135;45997 B15360.118;45864 B15360.144;46068 B15360.159;46119 B15360.136;46178 B15360.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13260 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-415725) 16777216, degreeTerms% "13260 1;13261 -\
    1;30903 -1;32489 -1;43870 -1;44881 -1;33002 -1;35556 -1;44943 -1;45029 -1;38959 -1;41081 -1;45\
    182 -1;45274 -1;41326 -1;41754 -1;45482 -1;45588 -1;39008 -1;41104 -1;45224 -1;45280 -1;41344 \
    -1;41796 -1;45515 -1;45596 -1;45651 -1;45711 -1;45913 -1;45997 -1;45864 -1;46068 -1;46119 -1;4\
    6178 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13261 B15360.88;30903 B15360.150;32489 B15360.105;43870 B15360.129;44881 B15360.163;33002 B153\
    60.141;35556 B15360.107;44943 B15360.130;45029 B15360.108;38959 B15360.148;41081 B15360.109;45\
    182 B15360.131;45274 B15360.160;41326 B15360.142;41754 B15360.111;45482 B15360.132;45588 B1536\
    0.154;39008 B15360.151;41104 B15360.113;45224 B15360.133;45280 B15360.114;41344 B15360.143;417\
    96 B15360.115;45515 B15360.134;45596 B15360.116;45651 B15360.149;45711 B15360.158;45913 B15360\
    .135;45997 B15360.118;45864 B15360.144;46068 B15360.159;46119 B15360.136;46178 B15360.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13267 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-167209) 8388608, degreeTerms% "13267 1;1327\
    3 -1;22458 -1;23891 -1;25552 -1;33044 -1;28847 -1;33761 -1;35408 -1;39730 -1;28882 -1;3378\
    5 -1;35432 -1;39753 -1;38679 -1;40519 -1;44126 -1;44544 -1;32491 -1;44877 -1;35553 -1;4502\
    4 -1;41076 -1;45268 -1;41747 -1;45580 -1;41103 -1;45282 -1;41792 -1;45598 -1;45708 -1;4599\
    8 -1;46065 -1;46179 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13273 B15360.88;22458 B15360.89;23891 B15360.90;25552 B15360.91;33044 B15360.92;28847 B15360.9\
    3;33761 B15360.94;35408 B15360.95;39730 B15360.96;28882 B15360.97;33785 B15360.98;35432 B15360\
    .99;39753 B15360.100;38679 B15360.101;40519 B15360.102;44126 B15360.103;44544 B15360.104;3249\
    1 B15360.105;44877 B15360.163;35553 B15360.107;45024 B15360.108;41076 B15360.109;45268 B15360.\
    160;41747 B15360.111;45580 B15360.154;41103 B15360.155;45282 B15360.166;41792 B15360.115;4559\
    8 B15360.116;45708 B15360.158;45998 B15360.118;46065 B15360.159;46179 B15360.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13267 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1458117) 33554432, degreeTerms% "13267 1;13\
    272 -1;23318 -1;23891 -1;31723 -1;33044 -1;31815 -1;33761 -1;39063 -1;39730 -1;31831 -1;33\
    785 -1;39075 -1;39753 -1;39982 -1;40519 -1;44428 -1;44544 -1;43914 -1;44877 -1;44937 -1;45\
    024 -1;45176 -1;45268 -1;45474 -1;45580 -1;45222 -1;45282 -1;45510 -1;45598 -1;45914 -1;45\
    998 -1;46120 -1;46179 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13272 B15360.88;23318 B15360.121;23891 B15360.90;31723 B15360.122;33044 B15360.92;31815 B\
      15360.123;33761 B15360.94;39063 B15360.124;39730 B15360.96;31831 B15360.125;33785 B15360\
      .98;39075 B15360.126;39753 B15360.100;39982 B15360.127;40519 B15360.102;44428 B15360.128\
      \x3b44544 B15360.104;43914 B15360.129;44877 B15360.163;44937 B15360.130;45024 B15360.108\
      \x3b45176 B15360.131;45268 B15360.160;45474 B15360.132;45580 B15360.154;45222 B15360.133\
      \x3b45282 B15360.166;45510 B15360.134;45598 B15360.116;45914 B15360.135;45998 B15360.118\
      \x3b46120 B15360.136;46179 B15360.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13267 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-166623) 8388608, degreeTerms% "13267 1;1327\
    1 -1;24385 -1;25552 -1;31723 -1;33044 -1;32779 -1;35408 -1;39063 -1;39730 -1;32814 -1;3543\
    2 -1;39075 -1;39753 -1;43996 -1;44126 -1;44428 -1;44544 -1;32975 -1;35553 -1;44937 -1;4502\
    4 -1;41281 -1;41747 -1;45474 -1;45580 -1;41314 -1;41792 -1;45510 -1;45598 -1;45837 -1;4606\
    5 -1;46120 -1;46179 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13271 B15360.88;24385 B15360.137;25552 B15360.91;31723 B15360.122;33044 B15360.92;32779 B\
      15360.138;35408 B15360.95;39063 B15360.124;39730 B15360.96;32814 B15360.139;35432 B15360\
      .99;39075 B15360.126;39753 B15360.100;43996 B15360.140;44126 B15360.103;44428 B15360.128\
      \x3b44544 B15360.104;32975 B15360.141;35553 B15360.107;44937 B15360.130;45024 B15360.108\
      \x3b41281 B15360.142;41747 B15360.111;45474 B15360.132;45580 B15360.154;41314 B15360.143\
      \x3b41792 B15360.115;45510 B15360.134;45598 B15360.116;45837 B15360.144;46065 B15360.159\
      \x3b46120 B15360.136;46179 B15360.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13267 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1699221) 67108864, degreeTerms% "13267 1;13\
    270 -1;26774 -1;28847 -1;31815 -1;33761 -1;32779 -1;35408 -1;39063 -1;39730 -1;38198 -1;38\
    679 -1;39982 -1;40519 -1;43996 -1;44126 -1;44428 -1;44544 -1;38955 -1;41076 -1;45176 -1;45\
    268 -1;41281 -1;41747 -1;45474 -1;45580 -1;45647 -1;45708 -1;45914 -1;45998 -1;45837 -1;46\
    065 -1;46120 -1;46179 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13270 B15360.88;26774 B15360.146;28847 B15360.93;31815 B15360.123;33761 B15360.94;32779 B\
      15360.138;35408 B15360.95;39063 B15360.124;39730 B15360.96;38198 B15360.147;38679 B15360\
      .101;39982 B15360.127;40519 B15360.102;43996 B15360.140;44126 B15360.103;44428 B15360.12\
      8;44544 B15360.104;38955 B15360.148;41076 B15360.109;45176 B15360.131;45268 B15360.160;4\
      1281 B15360.142;41747 B15360.111;45474 B15360.132;45580 B15360.154;45647 B15360.149;4570\
      8 B15360.158;45914 B15360.135;45998 B15360.118;45837 B15360.144;46065 B15360.159;46120 B\
      15360.136;46179 B15360.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13267 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1826451) 67108864, degreeTerms% "13267 1;13\
    269 -1;26828 -1;28882 -1;31831 -1;33785 -1;32814 -1;35432 -1;39075 -1;39753 -1;38198 -1;38\
    679 -1;39982 -1;40519 -1;43996 -1;44126 -1;44428 -1;44544 -1;39028 -1;41103 -1;45222 -1;45\
    282 -1;41314 -1;41792 -1;45510 -1;45598 -1;45647 -1;45708 -1;45914 -1;45998 -1;45837 -1;46\
    065 -1;46120 -1;46179 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13269 B15360.88;26828 B15360.161;28882 B15360.97;31831 B15360.125;33785 B15360.98;32814 B15360\
    .139;35432 B15360.99;39075 B15360.126;39753 B15360.100;38198 B15360.147;38679 B15360.101;3998\
    2 B15360.127;40519 B15360.102;43996 B15360.140;44126 B15360.103;44428 B15360.128;44544 B15360.\
    104;39028 B15360.151;41103 B15360.155;45222 B15360.133;45282 B15360.166;41314 B15360.143;4179\
    2 B15360.115;45510 B15360.134;45598 B15360.116;45647 B15360.149;45708 B15360.158;45914 B15360.\
    135;45998 B15360.118;45837 B15360.144;46065 B15360.159;46120 B15360.136;46179 B15360.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13267 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1925057) 67108864, degreeTerms% "13267 1;13\
    268 -1;30924 -1;32491 -1;43914 -1;44877 -1;32975 -1;35553 -1;44937 -1;45024 -1;38955 -1;41\
    076 -1;45176 -1;45268 -1;41281 -1;41747 -1;45474 -1;45580 -1;39028 -1;41103 -1;45222 -1;45\
    282 -1;41314 -1;41792 -1;45510 -1;45598 -1;45647 -1;45708 -1;45914 -1;45998 -1;45837 -1;46\
    065 -1;46120 -1;46179 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13268 B15360.88;30924 B15360.150;32491 B15360.105;43914 B15360.129;44877 B15360.163;32975 B153\
    60.141;35553 B15360.107;44937 B15360.130;45024 B15360.108;38955 B15360.148;41076 B15360.109;45\
    176 B15360.131;45268 B15360.160;41281 B15360.142;41747 B15360.111;45474 B15360.132;45580 B1536\
    0.154;39028 B15360.151;41103 B15360.155;45222 B15360.133;45282 B15360.166;41314 B15360.143;417\
    92 B15360.115;45510 B15360.134;45598 B15360.116;45647 B15360.149;45708 B15360.158;45914 B15360\
    .135;45998 B15360.118;45837 B15360.144;46065 B15360.159;46120 B15360.136;46179 B15360.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13274 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-58415) 4194304, degreeTerms% "13274 1;1328\
    0 -1;22459 -1;23892 -1;25553 -1;33045 -1;28852 -1;33764 -1;35410 -1;39732 -1;28877 -1;3378\
    2 -1;35430 -1;39751 -1;38681 -1;40520 -1;44127 -1;44545 -1;32492 -1;44879 -1;35554 -1;4502\
    6 -1;41080 -1;45272 -1;41750 -1;45583 -1;41101 -1;45281 -1;41789 -1;45597 -1;45709 -1;4599\
    9 -1;46066 -1;46180 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13280 B15360.88;22459 B15360.89;23892 B15360.90;25553 B15360.91;33045 B15360.92;28852 B15360.9\
    3;33764 B15360.94;35410 B15360.95;39732 B15360.96;28877 B15360.97;33782 B15360.98;35430 B15360\
    .99;39751 B15360.100;38681 B15360.101;40520 B15360.102;44127 B15360.103;44545 B15360.104;3249\
    2 B15360.105;44879 B15360.163;35554 B15360.107;45026 B15360.108;41080 B15360.109;45272 B15360.\
    160;41750 B15360.111;45583 B15360.154;41101 B15360.155;45281 B15360.114;41789 B15360.115;4559\
    7 B15360.116;45709 B15360.158;45999 B15360.118;46066 B15360.159;46180 B15360.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13274 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-203323) 8388608, degreeTerms% "13274 1;1327\
    9 -1;23319 -1;23892 -1;31724 -1;33045 -1;31818 -1;33764 -1;39065 -1;39732 -1;31828 -1;3378\
    2 -1;39073 -1;39751 -1;39984 -1;40520 -1;44429 -1;44545 -1;43915 -1;44879 -1;44940 -1;4502\
    6 -1;45180 -1;45272 -1;45477 -1;45583 -1;45218 -1;45281 -1;45507 -1;45597 -1;45915 -1;4599\
    9 -1;46121 -1;46180 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13279 B15360.88;23319 B15360.121;23892 B15360.90;31724 B15360.122;33045 B15360.92;31818 B\
      15360.123;33764 B15360.94;39065 B15360.124;39732 B15360.96;31828 B15360.125;33782 B15360\
      .98;39073 B15360.126;39751 B15360.100;39984 B15360.127;40520 B15360.102;44429 B15360.128\
      \x3b44545 B15360.104;43915 B15360.129;44879 B15360.163;44940 B15360.130;45026 B15360.108\
      \x3b45180 B15360.131;45272 B15360.160;45477 B15360.132;45583 B15360.154;45218 B15360.133\
      \x3b45281 B15360.114;45507 B15360.134;45597 B15360.116;45915 B15360.135;45999 B15360.118\
      \x3b46121 B15360.136;46180 B15360.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13274 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-964407) 67108864, degreeTerms% "13274 1;13\
    278 -1;24386 -1;25553 -1;31724 -1;33045 -1;32809 -1;35410 -1;39065 -1;39732 -1;32784 -1;35\
    430 -1;39073 -1;39751 -1;43997 -1;44127 -1;44429 -1;44545 -1;32976 -1;35554 -1;44940 -1;45\
    026 -1;41311 -1;41750 -1;45477 -1;45583 -1;41284 -1;41789 -1;45507 -1;45597 -1;45838 -1;46\
    066 -1;46121 -1;46180 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13278 B15360.88;24386 B15360.167;25553 B15360.91;31724 B15360.122;33045 B15360.92;32809 B\
      15360.138;35410 B15360.95;39065 B15360.124;39732 B15360.96;32784 B15360.139;35430 B15360\
      .99;39073 B15360.126;39751 B15360.100;43997 B15360.140;44127 B15360.103;44429 B15360.128\
      \x3b44545 B15360.104;32976 B15360.168;35554 B15360.107;44940 B15360.130;45026 B15360.108\
      \x3b41311 B15360.142;41750 B15360.111;45477 B15360.132;45583 B15360.154;41284 B15360.143\
      \x3b41789 B15360.115;45507 B15360.134;45597 B15360.116;45838 B15360.169;46066 B15360.159\
      \x3b46121 B15360.136;46180 B15360.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13274 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-298057) 16777216, degreeTerms% "13274 1;13\
    277 -1;26783 -1;28852 -1;31818 -1;33764 -1;32809 -1;35410 -1;39065 -1;39732 -1;38200 -1;38\
    681 -1;39984 -1;40520 -1;43997 -1;44127 -1;44429 -1;44545 -1;38965 -1;41080 -1;45180 -1;45\
    272 -1;41311 -1;41750 -1;45477 -1;45583 -1;45648 -1;45709 -1;45915 -1;45999 -1;45838 -1;46\
    066 -1;46121 -1;46180 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13277 B15360.88;26783 B15360.146;28852 B15360.93;31818 B15360.123;33764 B15360.94;32809 B\
      15360.138;35410 B15360.95;39065 B15360.124;39732 B15360.96;38200 B15360.147;38681 B15360\
      .101;39984 B15360.127;40520 B15360.102;43997 B15360.140;44127 B15360.103;44429 B15360.12\
      8;44545 B15360.104;38965 B15360.148;41080 B15360.109;45180 B15360.131;45272 B15360.160;4\
      1311 B15360.142;41750 B15360.111;45477 B15360.132;45583 B15360.154;45648 B15360.149;4570\
      9 B15360.158;45915 B15360.135;45999 B15360.118;45838 B15360.169;46066 B15360.159;46121 B\
      15360.136;46180 B15360.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13274 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-674967) 67108864, degreeTerms% "13274 1;13\
    276 -1;26789 -1;28877 -1;31828 -1;33782 -1;32784 -1;35430 -1;39073 -1;39751 -1;38200 -1;38\
    681 -1;39984 -1;40520 -1;43997 -1;44127 -1;44429 -1;44545 -1;38974 -1;41101 -1;45218 -1;45\
    281 -1;41284 -1;41789 -1;45507 -1;45597 -1;45648 -1;45709 -1;45915 -1;45999 -1;45838 -1;46\
    066 -1;46121 -1;46180 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13276 B15360.88;26789 B15360.161;28877 B15360.97;31828 B15360.125;33782 B15360.98;32784 B15360\
    .139;35430 B15360.99;39073 B15360.126;39751 B15360.100;38200 B15360.147;38681 B15360.101;3998\
    4 B15360.127;40520 B15360.102;43997 B15360.140;44127 B15360.103;44429 B15360.128;44545 B15360.\
    104;38974 B15360.151;41101 B15360.155;45218 B15360.133;45281 B15360.114;41284 B15360.143;4178\
    9 B15360.115;45507 B15360.134;45597 B15360.116;45648 B15360.149;45709 B15360.158;45915 B15360.\
    135;45999 B15360.118;45838 B15360.169;46066 B15360.159;46121 B15360.136;46180 B15360.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13274 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1103885) 33554432, degreeTerms% "13274 1;1\
    3275 -1;30925 -1;32492 -1;43915 -1;44879 -1;32976 -1;35554 -1;44940 -1;45026 -1;38965 -1;4\
    1080 -1;45180 -1;45272 -1;41311 -1;41750 -1;45477 -1;45583 -1;38974 -1;41101 -1;45218 -1;4\
    5281 -1;41284 -1;41789 -1;45507 -1;45597 -1;45648 -1;45709 -1;45915 -1;45999 -1;45838 -1;4\
    6066 -1;46121 -1;46180 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13275 B15360.88;30925 B15360.150;32492 B15360.105;43915 B15360.129;44879 B15360.163;32976 B153\
    60.168;35554 B15360.107;44940 B15360.130;45026 B15360.108;38965 B15360.148;41080 B15360.109;45\
    180 B15360.131;45272 B15360.160;41311 B15360.142;41750 B15360.111;45477 B15360.132;45583 B1536\
    0.154;38974 B15360.151;41101 B15360.155;45218 B15360.133;45281 B15360.114;41284 B15360.143;417\
    89 B15360.115;45507 B15360.134;45597 B15360.116;45648 B15360.149;45709 B15360.158;45915 B15360\
    .135;45999 B15360.118;45838 B15360.169;46066 B15360.159;46121 B15360.136;46180 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13281 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-47621) 2097152, degreeTerms% "13281 1;1328\
    7 -1;22460 -1;23893 -1;25556 -1;33047 -1;28848 -1;33762 -1;35411 -1;39734 -1;28878 -1;3378\
    3 -1;35434 -1;39755 -1;38678 -1;40518 -1;44128 -1;44546 -1;32494 -1;44880 -1;35557 -1;4502\
    7 -1;41078 -1;45270 -1;41752 -1;45585 -1;41103 -1;45282 -1;41794 -1;45599 -1;45712 -1;4600\
    0 -1;46069 -1;46181 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13287 B15360.88;22460 B15360.89;23893 B15360.90;25556 B15360.91;33047 B15360.92;28848 B15360.9\
    3;33762 B15360.94;35411 B15360.95;39734 B15360.96;28878 B15360.97;33783 B15360.98;35434 B15360\
    .99;39755 B15360.100;38678 B15360.101;40518 B15360.102;44128 B15360.103;44546 B15360.104;3249\
    4 B15360.105;44880 B15360.163;35557 B15360.107;45027 B15360.108;41078 B15360.109;45270 B15360.\
    160;41752 B15360.111;45585 B15360.154;41103 B15360.113;45282 B15360.114;41794 B15360.115;4559\
    9 B15360.116;45712 B15360.158;46000 B15360.118;46069 B15360.159;46181 B15360.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13281 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-204869) 8388608, degreeTerms% "13281 1;13286 -\
    1;23320 -1;23893 -1;31726 -1;33047 -1;31816 -1;33762 -1;39067 -1;39734 -1;31829 -1;33783 -1;39\
    077 -1;39755 -1;39981 -1;40518 -1;44432 -1;44546 -1;43916 -1;44880 -1;44941 -1;45027 -1;45178 \
    -1;45270 -1;45479 -1;45585 -1;45220 -1;45282 -1;45512 -1;45599 -1;45916 -1;46000 -1;46122 -1;4\
    6181 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13286 B15360.88;23320 B15360.121;23893 B15360.90;31726 B15360.122;33047 B15360.92;31816 B\
      15360.123;33762 B15360.94;39067 B15360.124;39734 B15360.96;31829 B15360.125;33783 B15360\
      .98;39077 B15360.126;39755 B15360.100;39981 B15360.127;40518 B15360.102;44432 B15360.128\
      \x3b44546 B15360.104;43916 B15360.129;44880 B15360.163;44941 B15360.130;45027 B15360.108\
      \x3b45178 B15360.131;45270 B15360.160;45479 B15360.132;45585 B15360.154;45220 B15360.133\
      \x3b45282 B15360.114;45512 B15360.134;45599 B15360.116;45916 B15360.135;46000 B15360.118\
      \x3b46122 B15360.136;46181 B15360.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15536
end
end

/- ENReplay.Batches.Degree.B0243 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15552


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13281 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-961747) 67108864, degreeTerms% "13281 1;13285 -\
    1;24405 -1;25556 -1;31726 -1;33047 -1;32825 -1;35411 -1;39067 -1;39734 -1;32835 -1;35434 -1;39\
    077 -1;39755 -1;43999 -1;44128 -1;44432 -1;44546 -1;33012 -1;35557 -1;44941 -1;45027 -1;41324 \
    -1;41752 -1;45479 -1;45585 -1;41342 -1;41794 -1;45512 -1;45599 -1;45867 -1;46069 -1;46122 -1;4\
    6181 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13285 B15552.0;24405 B15552.1;25556 B15552.2;31726 B15552.3;33047 B15552.4;32825 B15552.5;3541\
    1 B15552.6;39067 B15552.7;39734 B15552.8;32835 B15552.9;35434 B15552.10;39077 B15552.11;39755 \
    B15552.12;43999 B15552.13;44128 B15552.14;44432 B15552.15;44546 B15552.16;33012 B15552.17;3555\
    7 B15552.18;44941 B15552.19;45027 B15552.20;41324 B15552.21;41752 B15552.22;45479 B15552.23;45\
    585 B15552.24;41342 B15552.25;41794 B15552.26;45512 B15552.27;45599 B15552.28;45867 B15552.29;\
    46069 B15552.30;46122 B15552.31;46181 B15552.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13281 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1267931) 67108864, degreeTerms% "13281 1;13\
    284 -1;26775 -1;28848 -1;31816 -1;33762 -1;32825 -1;35411 -1;39067 -1;39734 -1;38197 -1;38\
    678 -1;39981 -1;40518 -1;43999 -1;44128 -1;44432 -1;44546 -1;38956 -1;41078 -1;45178 -1;45\
    270 -1;41324 -1;41752 -1;45479 -1;45585 -1;45654 -1;45712 -1;45916 -1;46000 -1;45867 -1;46\
    069 -1;46122 -1;46181 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13284 B15552.0;26775 B15552.33;28848 B15552.34;31816 B15552.35;33762 B15552.36;32825 B155\
      52.5;35411 B15552.6;39067 B15552.7;39734 B15552.8;38197 B15552.37;38678 B15552.38;39981 \
      B15552.39;40518 B15552.40;43999 B15552.13;44128 B15552.14;44432 B15552.15;44546 B15552.1\
      6;38956 B15552.41;41078 B15552.42;45178 B15552.43;45270 B15552.44;41324 B15552.21;41752 \
      B15552.22;45479 B15552.23;45585 B15552.24;45654 B15552.45;45712 B15552.46;45916 B15552.4\
      7;46000 B15552.48;45867 B15552.29;46069 B15552.30;46122 B15552.31;46181 B15552.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13281 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-868299) 67108864, degreeTerms% "13281 1;13283 -\
    1;26798 -1;28878 -1;31829 -1;33783 -1;32835 -1;35434 -1;39077 -1;39755 -1;38197 -1;38678 -1;39\
    981 -1;40518 -1;43999 -1;44128 -1;44432 -1;44546 -1;38984 -1;41103 -1;45220 -1;45282 -1;41342 \
    -1;41794 -1;45512 -1;45599 -1;45654 -1;45712 -1;45916 -1;46000 -1;45867 -1;46069 -1;46122 -1;4\
    6181 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13283 B15552.0;26798 B15552.49;28878 B15552.50;31829 B15552.51;33783 B15552.52;32835 B15552.9;\
    35434 B15552.10;39077 B15552.11;39755 B15552.12;38197 B15552.37;38678 B15552.38;39981 B15552.3\
    9;40518 B15552.40;43999 B15552.13;44128 B15552.14;44432 B15552.15;44546 B15552.16;38984 B15552\
    .53;41103 B15552.54;45220 B15552.55;45282 B15552.56;41342 B15552.25;41794 B15552.26;45512 B155\
    52.27;45599 B15552.28;45654 B15552.45;45712 B15552.46;45916 B15552.47;46000 B15552.48;45867 B1\
    5552.29;46069 B15552.30;46122 B15552.31;46181 B15552.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13281 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-320807) 16777216, degreeTerms% "13281 1;13282 -\
    1;30927 -1;32494 -1;43916 -1;44880 -1;33012 -1;35557 -1;44941 -1;45027 -1;38956 -1;41078 -1;45\
    178 -1;45270 -1;41324 -1;41752 -1;45479 -1;45585 -1;38984 -1;41103 -1;45220 -1;45282 -1;41342 \
    -1;41794 -1;45512 -1;45599 -1;45654 -1;45712 -1;45916 -1;46000 -1;45867 -1;46069 -1;46122 -1;4\
    6181 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13282 B15552.0;30927 B15552.57;32494 B15552.58;43916 B15552.59;44880 B15552.60;33012 B155\
      52.17;35557 B15552.18;44941 B15552.19;45027 B15552.20;38956 B15552.41;41078 B15552.42;45\
      178 B15552.43;45270 B15552.44;41324 B15552.21;41752 B15552.22;45479 B15552.23;45585 B155\
      52.24;38984 B15552.53;41103 B15552.54;45220 B15552.55;45282 B15552.56;41342 B15552.25;41\
      794 B15552.26;45512 B15552.27;45599 B15552.28;45654 B15552.45;45712 B15552.46;45916 B155\
      52.47;46000 B15552.48;45867 B15552.29;46069 B15552.30;46122 B15552.31;46181 B15552.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13288 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2276231) 67108864, degreeTerms% "13288 1;13293 \
    -1;22461 -1;23894 -1;25557 -1;33056 -1;28883 -2;33795 -2;35421 -2;39756 -2;38698 -1;40530 -1;4\
    4130 -1;44547 -1;32466 -1;44874 -1;35543 -1;45040 -1;41083 -2;45276 -2;41755 -2;45589 -2;4569\
    7 -1;46001 -1;46052 -1;46182 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13293 B15552.0;22461 B15552.61;23894 B15552.62;25557 B15552.2;33056 B15552.4;28883 B15552\
      .34;33795 B15552.36;35421 B15552.6;39756 B15552.8;28883 B15552.50;33795 B15552.52;35421 \
      B15552.10;39756 B15552.12;38698 B15552.38;40530 B15552.40;44130 B15552.14;44547 B15552.1\
      6;32466 B15552.58;44874 B15552.63;35543 B15552.18;45040 B15552.20;41083 B15552.64;45276 \
      B15552.44;41755 B15552.22;45589 B15552.24;41083 B15552.65;45276 B15552.66;41755 B15552.2\
      6;45589 B15552.67;45697 B15552.46;46001 B15552.48;46052 B15552.30;46182 B15552.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13288 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-138889) 4194304, degreeTerms% "13288 1;1329\
    2 -1;23321 -1;23894 -1;31727 -1;33056 -1;31832 -2;33795 -2;39078 -2;39756 -2;39991 -1;4053\
    0 -1;44433 -1;44547 -1;43897 -1;44874 -1;44953 -1;45040 -1;45207 -2;45276 -2;45495 -2;4558\
    9 -2;45917 -1;46001 -1;46123 -1;46182 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13292 B15552.0;23321 B15552.68;23894 B15552.62;31727 B15552.3;33056 B15552.4;31832 B15552\
      .35;33795 B15552.36;39078 B15552.7;39756 B15552.8;31832 B15552.51;33795 B15552.52;39078 \
      B15552.11;39756 B15552.12;39991 B15552.39;40530 B15552.40;44433 B15552.15;44547 B15552.1\
      6;43897 B15552.59;44874 B15552.63;44953 B15552.19;45040 B15552.20;45207 B15552.43;45276 \
      B15552.44;45495 B15552.23;45589 B15552.24;45207 B15552.55;45276 B15552.66;45495 B15552.2\
      7;45589 B15552.67;45917 B15552.47;46001 B15552.48;46123 B15552.31;46182 B15552.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13288 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2082137) 67108864, degreeTerms% "13288 1;13291 \
    -1;24406 -1;25557 -1;31727 -1;33056 -1;32846 -2;35421 -2;39078 -2;39756 -2;44002 -1;44130 -1;4\
    4433 -1;44547 -1;32994 -1;35543 -1;44953 -1;45040 -1;41327 -2;41755 -2;45495 -2;45589 -2;4585\
    3 -1;46052 -1;46123 -1;46182 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13291 B15552.0;24406 B15552.1;25557 B15552.2;31727 B15552.3;33056 B15552.4;32846 B15552.5;3542\
    1 B15552.6;39078 B15552.7;39756 B15552.8;32846 B15552.9;35421 B15552.10;39078 B15552.11;39756 \
    B15552.12;44002 B15552.13;44130 B15552.14;44433 B15552.15;44547 B15552.16;32994 B15552.17;3554\
    3 B15552.18;44953 B15552.19;45040 B15552.20;41327 B15552.21;41755 B15552.22;45495 B15552.23;45\
    589 B15552.24;41327 B15552.25;41755 B15552.26;45495 B15552.27;45589 B15552.67;45853 B15552.29;\
    46052 B15552.30;46123 B15552.31;46182 B15552.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13288 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1867431) 67108864, degreeTerms% "13288 1;13\
    290 -1;26829 -1;28883 -1;31832 -1;33795 -1;32846 -1;35421 -1;39078 -1;39756 -1;38209 -1;38\
    698 -1;39991 -1;40530 -1;44002 -1;44130 -1;44433 -1;44547 -1;38996 -1;41083 -1;45207 -1;45\
    276 -1;41327 -1;41755 -1;45495 -1;45589 -1;45635 -1;45697 -1;45917 -1;46001 -1;45853 -1;46\
    052 -1;46123 -1;46182 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13290 B15552.69;26829 B15552.33;28883 B15552.34;31832 B15552.35;33795 B15552.36;32846 B15\
      552.5;35421 B15552.6;39078 B15552.7;39756 B15552.8;38209 B15552.37;38698 B15552.38;3999\
      1 B15552.39;40530 B15552.40;44002 B15552.13;44130 B15552.14;44433 B15552.15;44547 B15552\
      .16;38996 B15552.41;41083 B15552.64;45207 B15552.43;45276 B15552.44;41327 B15552.21;4175\
      5 B15552.22;45495 B15552.23;45589 B15552.24;45635 B15552.45;45697 B15552.46;45917 B15552\
      .47;46001 B15552.48;45853 B15552.29;46052 B15552.30;46123 B15552.31;46182 B15552.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1867431) 67108864, degreeTerms% "13288 1;13\
    290 -1;26829 -1;28883 -1;31832 -1;33795 -1;32846 -1;35421 -1;39078 -1;39756 -1;38209 -1;38\
    698 -1;39991 -1;40530 -1;44002 -1;44130 -1;44433 -1;44547 -1;38996 -1;41083 -1;45207 -1;45\
    276 -1;41327 -1;41755 -1;45495 -1;45589 -1;45635 -1;45697 -1;45917 -1;46001 -1;45853 -1;46\
    052 -1;46123 -1;46182 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13288 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1967641) 67108864, degreeTerms% "13288 1;13289 \
    -1;30891 -1;32466 -1;43897 -1;44874 -1;32994 -1;35543 -1;44953 -1;45040 -1;38996 -2;41083 -2;4\
    5207 -2;45276 -2;41327 -2;41755 -2;45495 -2;45589 -2;45635 -1;45697 -1;45917 -1;46001 -1;4585\
    3 -1;46052 -1;46123 -1;46182 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13289 B15552.0;30891 B15552.57;32466 B15552.58;43897 B15552.59;44874 B15552.63;32994 B155\
      52.17;35543 B15552.18;44953 B15552.19;45040 B15552.20;38996 B15552.41;41083 B15552.64;45\
      207 B15552.43;45276 B15552.44;41327 B15552.21;41755 B15552.22;45495 B15552.23;45589 B155\
      52.24;38996 B15552.53;41083 B15552.65;45207 B15552.55;45276 B15552.66;41327 B15552.25;41\
      755 B15552.26;45495 B15552.27;45589 B15552.67;45635 B15552.45;45697 B15552.46;45917 B155\
      52.47;46001 B15552.48;45853 B15552.29;46052 B15552.30;46123 B15552.31;46182 B15552.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13294 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-626497) 67108864, degreeTerms% "13294 1;13299 \
    -1;22463 -1;23896 -1;25559 -1;33057 -1;28888 -2;33796 -2;35424 -2;39757 -2;38699 -1;40531 -1;4\
    4131 -1;44548 -1;32474 -1;44878 -1;35547 -1;45042 -1;41087 -2;45279 -2;41761 -2;45593 -2;4570\
    1 -1;46005 -1;46057 -1;46184 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13299 B15552.0;22463 B15552.61;23896 B15552.62;25559 B15552.2;33057 B15552.4;28888 B15552\
      .34;33796 B15552.36;35424 B15552.6;39757 B15552.8;28888 B15552.50;33796 B15552.52;35424 \
      B15552.10;39757 B15552.12;38699 B15552.38;40531 B15552.40;44131 B15552.14;44548 B15552.1\
      6;32474 B15552.58;44878 B15552.63;35547 B15552.18;45042 B15552.20;41087 B15552.64;45279 \
      B15552.70;41761 B15552.22;45593 B15552.24;41087 B15552.65;45279 B15552.71;41761 B15552.2\
      6;45593 B15552.67;45701 B15552.46;46005 B15552.48;46057 B15552.30;46184 B15552.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13294 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-595203) 67108864, degreeTerms% "13294 1;13298 \
    -1;23294 -1;23896 -1;31706 -1;33057 -1;31787 -2;33796 -2;39079 -2;39757 -2;39958 -1;40531 -1;4\
    4434 -1;44548 -1;43884 -1;44878 -1;44948 -1;45042 -1;45212 -2;45279 -2;45499 -2;45593 -2;4592\
    1 -1;46005 -1;46125 -1;46184 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13298 B15552.0;23294 B15552.68;23896 B15552.62;31706 B15552.72;33057 B15552.4;31787 B15552.35;\
    33796 B15552.36;39079 B15552.7;39757 B15552.8;31787 B15552.51;33796 B15552.52;39079 B15552.11;\
    39757 B15552.12;39958 B15552.39;40531 B15552.40;44434 B15552.15;44548 B15552.16;43884 B15552.5\
    9;44878 B15552.63;44948 B15552.73;45042 B15552.20;45212 B15552.43;45279 B15552.70;45499 B15552\
    .23;45593 B15552.24;45212 B15552.55;45279 B15552.71;45499 B15552.27;45593 B15552.67;45921 B155\
    52.47;46005 B15552.48;46125 B15552.31;46184 B15552.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13294 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-132661) 33554432, degreeTerms% "13294 1;13297 \
    -1;24378 -1;25559 -1;31706 -1;33057 -1;32804 -2;35424 -2;39079 -2;39757 -2;44003 -1;44131 -1;4\
    4434 -1;44548 -1;32981 -1;35547 -1;44948 -1;45042 -1;41303 -2;41761 -2;45499 -2;45593 -2;4584\
    6 -1;46057 -1;46125 -1;46184 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13297 B15552.0;24378 B15552.1;25559 B15552.2;31706 B15552.72;33057 B15552.4;32804 B15552.5;354\
    24 B15552.6;39079 B15552.7;39757 B15552.8;32804 B15552.9;35424 B15552.10;39079 B15552.11;3975\
    7 B15552.12;44003 B15552.13;44131 B15552.14;44434 B15552.15;44548 B15552.16;32981 B15552.17;35\
    547 B15552.18;44948 B15552.73;45042 B15552.20;41303 B15552.21;41761 B15552.22;45499 B15552.23;\
    45593 B15552.24;41303 B15552.25;41761 B15552.26;45499 B15552.27;45593 B15552.67;45846 B15552.2\
    9;46057 B15552.30;46125 B15552.31;46184 B15552.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13294 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1865283) 67108864, degreeTerms% "13294 1;1\
    3296 -1;26830 -1;28888 -1;31787 -1;33796 -1;32804 -1;35424 -1;39079 -1;39757 -1;38210 -1;3\
    8699 -1;39958 -1;40531 -1;44003 -1;44131 -1;44434 -1;44548 -1;39002 -1;41087 -1;45212 -1;4\
    5279 -1;41303 -1;41761 -1;45499 -1;45593 -1;45639 -1;45701 -1;45921 -1;46005 -1;45846 -1;4\
    6057 -1;46125 -1;46184 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13296 B15552.69;26830 B15552.33;28888 B15552.34;31787 B15552.35;33796 B15552.36;32804 B15\
      552.5;35424 B15552.6;39079 B15552.7;39757 B15552.8;38210 B15552.37;38699 B15552.38;3995\
      8 B15552.39;40531 B15552.40;44003 B15552.13;44131 B15552.14;44434 B15552.15;44548 B15552\
      .16;39002 B15552.41;41087 B15552.64;45212 B15552.43;45279 B15552.70;41303 B15552.21;4176\
      1 B15552.22;45499 B15552.23;45593 B15552.24;45639 B15552.45;45701 B15552.46;45921 B15552\
      .47;46005 B15552.48;45846 B15552.29;46057 B15552.30;46125 B15552.31;46184 B15552.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1865283) 67108864, degreeTerms% "13294 1;1\
    3296 -1;26830 -1;28888 -1;31787 -1;33796 -1;32804 -1;35424 -1;39079 -1;39757 -1;38210 -1;3\
    8699 -1;39958 -1;40531 -1;44003 -1;44131 -1;44434 -1;44548 -1;39002 -1;41087 -1;45212 -1;4\
    5279 -1;41303 -1;41761 -1;45499 -1;45593 -1;45639 -1;45701 -1;45921 -1;46005 -1;45846 -1;4\
    6057 -1;46125 -1;46184 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13294 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-910331) 67108864, degreeTerms% "13294 1;13295 \
    -1;30898 -1;32474 -1;43884 -1;44878 -1;32981 -1;35547 -1;44948 -1;45042 -1;39002 -2;41087 -2;4\
    5212 -2;45279 -2;41303 -2;41761 -2;45499 -2;45593 -2;45639 -1;45701 -1;45921 -1;46005 -1;4584\
    6 -1;46057 -1;46125 -1;46184 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13295 B15552.0;30898 B15552.57;32474 B15552.58;43884 B15552.59;44878 B15552.63;32981 B155\
      52.17;35547 B15552.18;44948 B15552.73;45042 B15552.20;39002 B15552.41;41087 B15552.64;45\
      212 B15552.43;45279 B15552.70;41303 B15552.21;41761 B15552.22;45499 B15552.23;45593 B155\
      52.24;39002 B15552.53;41087 B15552.65;45212 B15552.55;45279 B15552.71;41303 B15552.25;41\
      761 B15552.26;45499 B15552.27;45593 B15552.67;45639 B15552.45;45701 B15552.46;45921 B155\
      52.47;46005 B15552.48;45846 B15552.29;46057 B15552.30;46125 B15552.31;46184 B15552.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15568


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13300 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-132715) 67108864, degreeTerms% "13300 1;13305 -\
    1;22464 -1;23897 -1;25562 -1;33059 -1;28889 -2;33798 -2;35427 -2;39759 -2;38700 -1;40532 -1;44\
    132 -1;44549 -1;32471 -1;44877 -1;35548 -1;45045 -1;41089 -2;45282 -2;41766 -2;45599 -2;45703 \
    -1;46006 -1;46059 -1;46185 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13305 B15552.0;22464 B15552.61;23897 B15552.62;25562 B15552.2;33059 B15552.4;28889 B15552\
      .34;33798 B15552.36;35427 B15552.6;39759 B15552.8;28889 B15552.50;33798 B15552.52;35427 \
      B15552.10;39759 B15552.12;38700 B15552.38;40532 B15552.40;44132 B15552.14;44549 B15552.1\
      6;32471 B15552.58;44877 B15552.63;35548 B15552.18;45045 B15552.20;41089 B15552.42;45282 \
      B15552.44;41766 B15552.22;45599 B15552.24;41089 B15552.54;45282 B15552.66;41766 B15552.2\
      6;45599 B15552.67;45703 B15552.46;46006 B15552.48;46059 B15552.30;46185 B15552.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13300 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-168403) 33554432, degreeTerms% "13300 1;13304 -\
    1;23301 -1;23897 -1;31714 -1;33059 -1;31806 -2;33798 -2;39081 -2;39759 -2;39973 -1;40532 -1;44\
    436 -1;44549 -1;43867 -1;44877 -1;44957 -1;45045 -1;45215 -2;45282 -2;45505 -2;45599 -2;45922 \
    -1;46006 -1;46126 -1;46185 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13304 B15552.0;23301 B15552.68;23897 B15552.62;31714 B15552.72;33059 B15552.4;31806 B15552.35;\
    33798 B15552.36;39081 B15552.7;39759 B15552.8;31806 B15552.51;33798 B15552.52;39081 B15552.11;\
    39759 B15552.12;39973 B15552.39;40532 B15552.40;44436 B15552.15;44549 B15552.16;43867 B15552.5\
    9;44877 B15552.63;44957 B15552.19;45045 B15552.20;45215 B15552.43;45282 B15552.44;45505 B15552\
    .23;45599 B15552.24;45215 B15552.55;45282 B15552.66;45505 B15552.27;45599 B15552.67;45922 B155\
    52.47;46006 B15552.48;46126 B15552.31;46185 B15552.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13300 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-312973) 67108864, degreeTerms% "13300 1;13303 -\
    1;24407 -1;25562 -1;31714 -1;33059 -1;32848 -2;35427 -2;39081 -2;39759 -2;44004 -1;44132 -1;44\
    436 -1;44549 -1;32995 -1;35548 -1;44957 -1;45045 -1;41333 -2;41766 -2;45505 -2;45599 -2;45857 \
    -1;46059 -1;46126 -1;46185 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13303 B15552.0;24407 B15552.1;25562 B15552.2;31714 B15552.72;33059 B15552.4;32848 B15552.5;354\
    27 B15552.6;39081 B15552.7;39759 B15552.8;32848 B15552.9;35427 B15552.10;39081 B15552.11;3975\
    9 B15552.12;44004 B15552.13;44132 B15552.14;44436 B15552.15;44549 B15552.16;32995 B15552.17;35\
    548 B15552.18;44957 B15552.19;45045 B15552.20;41333 B15552.21;41766 B15552.22;45505 B15552.23;\
    45599 B15552.24;41333 B15552.25;41766 B15552.26;45505 B15552.27;45599 B15552.67;45857 B15552.2\
    9;46059 B15552.30;46126 B15552.31;46185 B15552.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13300 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-331871) 67108864, degreeTerms% "13300 1;13302 -\
    1;26831 -1;28889 -1;31806 -1;33798 -1;32848 -1;35427 -1;39081 -1;39759 -1;38211 -1;38700 -1;39\
    973 -1;40532 -1;44004 -1;44132 -1;44436 -1;44549 -1;38997 -1;41089 -1;45215 -1;45282 -1;41333 \
    -1;41766 -1;45505 -1;45599 -1;45641 -1;45703 -1;45922 -1;46006 -1;45857 -1;46059 -1;46126 -1;4\
    6185 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13302 B15552.69;26831 B15552.33;28889 B15552.34;31806 B15552.35;33798 B15552.36;32848 B15\
      552.5;35427 B15552.6;39081 B15552.7;39759 B15552.8;38211 B15552.37;38700 B15552.38;3997\
      3 B15552.39;40532 B15552.40;44004 B15552.13;44132 B15552.14;44436 B15552.15;44549 B15552\
      .16;38997 B15552.41;41089 B15552.42;45215 B15552.43;45282 B15552.44;41333 B15552.21;4176\
      6 B15552.22;45505 B15552.23;45599 B15552.24;45641 B15552.45;45703 B15552.46;45922 B15552\
      .47;46006 B15552.48;45857 B15552.29;46059 B15552.30;46126 B15552.31;46185 B15552.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-331871) 67108864, degreeTerms% "13300 1;13302 -\
    1;26831 -1;28889 -1;31806 -1;33798 -1;32848 -1;35427 -1;39081 -1;39759 -1;38211 -1;38700 -1;39\
    973 -1;40532 -1;44004 -1;44132 -1;44436 -1;44549 -1;38997 -1;41089 -1;45215 -1;45282 -1;41333 \
    -1;41766 -1;45505 -1;45599 -1;45641 -1;45703 -1;45922 -1;46006 -1;45857 -1;46059 -1;46126 -1;4\
    6185 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13300 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-395827) 67108864, degreeTerms% "13300 1;13301 -\
    1;30892 -1;32471 -1;43867 -1;44877 -1;32995 -1;35548 -1;44957 -1;45045 -1;38997 -2;41089 -2;45\
    215 -2;45282 -2;41333 -2;41766 -2;45505 -2;45599 -2;45641 -1;45703 -1;45922 -1;46006 -1;45857 \
    -1;46059 -1;46126 -1;46185 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13301 B15552.0;30892 B15552.57;32471 B15552.58;43867 B15552.59;44877 B15552.63;32995 B155\
      52.17;35548 B15552.18;44957 B15552.19;45045 B15552.20;38997 B15552.41;41089 B15552.42;45\
      215 B15552.43;45282 B15552.44;41333 B15552.21;41766 B15552.22;45505 B15552.23;45599 B155\
      52.24;38997 B15552.53;41089 B15552.54;45215 B15552.55;45282 B15552.66;41333 B15552.25;41\
      766 B15552.26;45505 B15552.27;45599 B15552.67;45641 B15552.45;45703 B15552.46;45922 B155\
      52.47;46006 B15552.48;45857 B15552.29;46059 B15552.30;46126 B15552.31;46185 B15552.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13306 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-738165) 33554432, degreeTerms% "13306 1;13312 -\
    1;22465 -1;23899 -1;25560 -1;33060 -1;28885 -1;33799 -1;35423 -1;39760 -1;28890 -1;33802 -1;35\
    425 -1;39762 -1;38702 -1;40534 -1;44133 -1;44551 -1;32473 -1;44881 -1;35546 -1;45041 -1;41086 \
    -1;45278 -1;41759 -1;45591 -1;41088 -1;45280 -1;41762 -1;45594 -1;45700 -1;46007 -1;46056 -1;4\
    6186 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13312 B15552.0;22465 B15552.61;23899 B15552.62;25560 B15552.2;33060 B15552.4;28885 B15552\
      .34;33799 B15552.36;35423 B15552.6;39760 B15552.8;28890 B15552.50;33802 B15552.52;35425 \
      B15552.10;39762 B15552.12;38702 B15552.38;40534 B15552.40;44133 B15552.14;44551 B15552.1\
      6;32473 B15552.58;44881 B15552.63;35546 B15552.18;45041 B15552.20;41086 B15552.64;45278 \
      B15552.44;41759 B15552.22;45591 B15552.24;41088 B15552.65;45280 B15552.71;41762 B15552.2\
      6;45594 B15552.67;45700 B15552.46;46007 B15552.48;46056 B15552.30;46186 B15552.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13306 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-119215) 8388608, degreeTerms% "13306 1;1331\
    1 -1;23322 -1;23899 -1;31725 -1;33060 -1;31833 -1;33799 -1;39082 -1;39760 -1;31836 -1;3380\
    2 -1;39084 -1;39762 -1;39993 -1;40534 -1;44438 -1;44551 -1;43901 -1;44881 -1;44939 -1;4504\
    1 -1;45209 -1;45278 -1;45497 -1;45591 -1;45213 -1;45280 -1;45500 -1;45594 -1;45923 -1;4600\
    7 -1;46127 -1;46186 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13311 B15552.0;23322 B15552.68;23899 B15552.62;31725 B15552.72;33060 B15552.4;31833 B15552.35;\
    33799 B15552.36;39082 B15552.7;39760 B15552.8;31836 B15552.51;33802 B15552.52;39084 B15552.11;\
    39762 B15552.12;39993 B15552.39;40534 B15552.40;44438 B15552.15;44551 B15552.16;43901 B15552.5\
    9;44881 B15552.63;44939 B15552.73;45041 B15552.20;45209 B15552.43;45278 B15552.44;45497 B15552\
    .23;45591 B15552.24;45213 B15552.55;45280 B15552.71;45500 B15552.27;45594 B15552.67;45923 B155\
    52.47;46007 B15552.48;46127 B15552.31;46186 B15552.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13306 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1017363) 67108864, degreeTerms% "13306 1;13\
    310 -1;24387 -1;25560 -1;31725 -1;33060 -1;32783 -1;35423 -1;39082 -1;39760 -1;32813 -1;35\
    425 -1;39084 -1;39762 -1;44005 -1;44133 -1;44438 -1;44551 -1;32972 -1;35546 -1;44939 -1;45\
    041 -1;41282 -1;41759 -1;45497 -1;45591 -1;41312 -1;41762 -1;45500 -1;45594 -1;45836 -1;46\
    056 -1;46127 -1;46186 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13310 B15552.0;24387 B15552.1;25560 B15552.2;31725 B15552.72;33060 B15552.4;32783 B15552.5;354\
    23 B15552.6;39082 B15552.7;39760 B15552.8;32813 B15552.9;35425 B15552.10;39084 B15552.11;3976\
    2 B15552.12;44005 B15552.13;44133 B15552.14;44438 B15552.15;44551 B15552.16;32972 B15552.17;35\
    546 B15552.18;44939 B15552.73;45041 B15552.20;41282 B15552.21;41759 B15552.22;45497 B15552.23;\
    45591 B15552.24;41312 B15552.25;41762 B15552.26;45500 B15552.27;45594 B15552.67;45836 B15552.2\
    9;46056 B15552.30;46127 B15552.31;46186 B15552.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13306 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-128765) 16777216, degreeTerms% "13306 1;13309 -\
    1;26790 -1;28885 -1;31833 -1;33799 -1;32783 -1;35423 -1;39082 -1;39760 -1;38213 -1;38702 -1;39\
    993 -1;40534 -1;44005 -1;44133 -1;44438 -1;44551 -1;38969 -1;41086 -1;45209 -1;45278 -1;41282 \
    -1;41759 -1;45497 -1;45591 -1;45638 -1;45700 -1;45923 -1;46007 -1;45836 -1;46056 -1;46127 -1;4\
    6186 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13309 B15552.0;26790 B15552.33;28885 B15552.34;31833 B15552.35;33799 B15552.36;32783 B155\
      52.5;35423 B15552.6;39082 B15552.7;39760 B15552.8;38213 B15552.37;38702 B15552.38;39993 \
      B15552.39;40534 B15552.40;44005 B15552.13;44133 B15552.14;44438 B15552.15;44551 B15552.1\
      6;38969 B15552.41;41086 B15552.64;45209 B15552.43;45278 B15552.44;41282 B15552.21;41759 \
      B15552.22;45497 B15552.23;45591 B15552.24;45638 B15552.45;45700 B15552.46;45923 B15552.4\
      7;46007 B15552.48;45836 B15552.29;46056 B15552.30;46127 B15552.31;46186 B15552.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13306 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-746867) 67108864, degreeTerms% "13306 1;13\
    308 -1;26832 -1;28890 -1;31836 -1;33802 -1;32813 -1;35425 -1;39084 -1;39762 -1;38213 -1;38\
    702 -1;39993 -1;40534 -1;44005 -1;44133 -1;44438 -1;44551 -1;39003 -1;41088 -1;45213 -1;45\
    280 -1;41312 -1;41762 -1;45500 -1;45594 -1;45638 -1;45700 -1;45923 -1;46007 -1;45836 -1;46\
    056 -1;46127 -1;46186 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13308 B15552.0;26832 B15552.49;28890 B15552.50;31836 B15552.51;33802 B15552.52;32813 B15552.9;\
    35425 B15552.10;39084 B15552.11;39762 B15552.12;38213 B15552.37;38702 B15552.38;39993 B15552.3\
    9;40534 B15552.40;44005 B15552.13;44133 B15552.14;44438 B15552.15;44551 B15552.16;39003 B15552\
    .53;41088 B15552.65;45213 B15552.55;45280 B15552.71;41312 B15552.25;41762 B15552.26;45500 B155\
    52.27;45594 B15552.67;45638 B15552.45;45700 B15552.46;45923 B15552.47;46007 B15552.48;45836 B1\
    5552.29;46056 B15552.30;46127 B15552.31;46186 B15552.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13306 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-244841) 16777216, degreeTerms% "13306 1;13\
    307 -1;30897 -1;32473 -1;43901 -1;44881 -1;32972 -1;35546 -1;44939 -1;45041 -1;38969 -1;41\
    086 -1;45209 -1;45278 -1;41282 -1;41759 -1;45497 -1;45591 -1;39003 -1;41088 -1;45213 -1;45\
    280 -1;41312 -1;41762 -1;45500 -1;45594 -1;45638 -1;45700 -1;45923 -1;46007 -1;45836 -1;46\
    056 -1;46127 -1;46186 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13307 B15552.0;30897 B15552.57;32473 B15552.58;43901 B15552.59;44881 B15552.63;32972 B155\
      52.17;35546 B15552.18;44939 B15552.73;45041 B15552.20;38969 B15552.41;41086 B15552.64;45\
      209 B15552.43;45278 B15552.44;41282 B15552.21;41759 B15552.22;45497 B15552.23;45591 B155\
      52.24;39003 B15552.53;41088 B15552.65;45213 B15552.55;45280 B15552.71;41312 B15552.25;41\
      762 B15552.26;45500 B15552.27;45594 B15552.67;45638 B15552.45;45700 B15552.46;45923 B155\
      52.47;46007 B15552.48;45836 B15552.29;46056 B15552.30;46127 B15552.31;46186 B15552.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13313 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-41113) 4194304, degreeTerms% "13313 1;1331\
    8 -1;22466 -1;23900 -1;25563 -1;33062 -1;28886 -2;33800 -2;35426 -2;39764 -2;38701 -1;4053\
    3 -1;44134 -1;44552 -1;32475 -1;44882 -1;35549 -1;45043 -1;41088 -2;45280 -2;41764 -2;4559\
    6 -2;45705 -1;46008 -1;46061 -1;46187 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13318 B15552.0;22466 B15552.61;23900 B15552.62;25563 B15552.2;33062 B15552.4;28886 B15552\
      .34;33800 B15552.36;35426 B15552.6;39764 B15552.8;28886 B15552.50;33800 B15552.52;35426 \
      B15552.10;39764 B15552.12;38701 B15552.38;40533 B15552.40;44134 B15552.14;44552 B15552.1\
      6;32475 B15552.58;44882 B15552.63;35549 B15552.18;45043 B15552.20;41088 B15552.42;45280 \
      B15552.44;41764 B15552.22;45596 B15552.24;41088 B15552.54;45280 B15552.66;41764 B15552.2\
      6;45596 B15552.67;45705 B15552.46;46008 B15552.48;46061 B15552.30;46187 B15552.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13313 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-249675) 33554432, degreeTerms% "13313 1;13317 \
    -1;23323 -1;23900 -1;31729 -1;33062 -1;31834 -2;33800 -2;39086 -2;39764 -2;39992 -1;40533 -1;4\
    4440 -1;44552 -1;43902 -1;44882 -1;44955 -1;45043 -1;45211 -2;45280 -2;45502 -2;45596 -2;4592\
    4 -1;46008 -1;46128 -1;46187 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13317 B15552.0;23323 B15552.68;23900 B15552.62;31729 B15552.3;33062 B15552.4;31834 B15552\
      .35;33800 B15552.36;39086 B15552.7;39764 B15552.8;31834 B15552.51;33800 B15552.52;39086 \
      B15552.11;39764 B15552.12;39992 B15552.39;40533 B15552.40;44440 B15552.15;44552 B15552.1\
      6;43902 B15552.59;44882 B15552.63;44955 B15552.19;45043 B15552.20;45211 B15552.43;45280 \
      B15552.44;45502 B15552.23;45596 B15552.24;45211 B15552.55;45280 B15552.66;45502 B15552.2\
      7;45596 B15552.67;45924 B15552.47;46008 B15552.48;46128 B15552.31;46187 B15552.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13313 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-347667) 67108864, degreeTerms% "13313 1;13316 \
    -1;24408 -1;25563 -1;31729 -1;33062 -1;32834 -2;35426 -2;39086 -2;39764 -2;44007 -1;44134 -1;4\
    4440 -1;44552 -1;32999 -1;35549 -1;44955 -1;45043 -1;41331 -2;41764 -2;45502 -2;45596 -2;4585\
    9 -1;46061 -1;46128 -1;46187 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13316 B15552.0;24408 B15552.1;25563 B15552.2;31729 B15552.3;33062 B15552.4;32834 B15552.5;3542\
    6 B15552.6;39086 B15552.7;39764 B15552.8;32834 B15552.9;35426 B15552.10;39086 B15552.11;39764 \
    B15552.12;44007 B15552.13;44134 B15552.14;44440 B15552.15;44552 B15552.16;32999 B15552.17;3554\
    9 B15552.18;44955 B15552.19;45043 B15552.20;41331 B15552.21;41764 B15552.22;45502 B15552.23;45\
    596 B15552.24;41331 B15552.25;41764 B15552.26;45502 B15552.27;45596 B15552.67;45859 B15552.29;\
    46061 B15552.30;46128 B15552.31;46187 B15552.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13313 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-439365) 67108864, degreeTerms% "13313 1;13\
    315 -1;26799 -1;28886 -1;31834 -1;33800 -1;32834 -1;35426 -1;39086 -1;39764 -1;38212 -1;38\
    701 -1;39992 -1;40533 -1;44007 -1;44134 -1;44440 -1;44552 -1;38979 -1;41088 -1;45211 -1;45\
    280 -1;41331 -1;41764 -1;45502 -1;45596 -1;45643 -1;45705 -1;45924 -1;46008 -1;45859 -1;46\
    061 -1;46128 -1;46187 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13315 B15552.69;26799 B15552.33;28886 B15552.34;31834 B15552.35;33800 B15552.36;32834 B15\
      552.5;35426 B15552.6;39086 B15552.7;39764 B15552.8;38212 B15552.37;38701 B15552.38;3999\
      2 B15552.39;40533 B15552.40;44007 B15552.13;44134 B15552.14;44440 B15552.15;44552 B15552\
      .16;38979 B15552.41;41088 B15552.42;45211 B15552.43;45280 B15552.44;41331 B15552.21;4176\
      4 B15552.22;45502 B15552.23;45596 B15552.24;45643 B15552.45;45705 B15552.46;45924 B15552\
      .47;46008 B15552.48;45859 B15552.29;46061 B15552.30;46128 B15552.31;46187 B15552.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15584


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13313 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-439365) 67108864, degreeTerms% "13313 1;13315 -\
    1;26799 -1;28886 -1;31834 -1;33800 -1;32834 -1;35426 -1;39086 -1;39764 -1;38212 -1;38701 -1;39\
    992 -1;40533 -1;44007 -1;44134 -1;44440 -1;44552 -1;38979 -1;41088 -1;45211 -1;45280 -1;41331 \
    -1;41764 -1;45502 -1;45596 -1;45643 -1;45705 -1;45924 -1;46008 -1;45859 -1;46061 -1;46128 -1;4\
    6187 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13315 B15552.69;26799 B15552.33;28886 B15552.34;31834 B15552.35;33800 B15552.36;32834 B15\
      552.5;35426 B15552.6;39086 B15552.7;39764 B15552.8;38212 B15552.37;38701 B15552.38;3999\
      2 B15552.39;40533 B15552.40;44007 B15552.13;44134 B15552.14;44440 B15552.15;44552 B15552\
      .16;38979 B15552.41;41088 B15552.42;45211 B15552.43;45280 B15552.44;41331 B15552.21;4176\
      4 B15552.22;45502 B15552.23;45596 B15552.24;45643 B15552.45;45705 B15552.46;45924 B15552\
      .47;46008 B15552.48;45859 B15552.29;46061 B15552.30;46128 B15552.31;46187 B15552.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13313 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-18775) 4194304, degreeTerms% "13313 1;1331\
    4 -1;30899 -1;32475 -1;43902 -1;44882 -1;32999 -1;35549 -1;44955 -1;45043 -1;38979 -2;4108\
    8 -2;45211 -2;45280 -2;41331 -2;41764 -2;45502 -2;45596 -2;45643 -1;45705 -1;45924 -1;4600\
    8 -1;45859 -1;46061 -1;46128 -1;46187 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13314 B15552.0;30899 B15552.57;32475 B15552.58;43902 B15552.59;44882 B15552.63;32999 B155\
      52.17;35549 B15552.18;44955 B15552.19;45043 B15552.20;38979 B15552.41;41088 B15552.42;45\
      211 B15552.43;45280 B15552.44;41331 B15552.21;41764 B15552.22;45502 B15552.23;45596 B155\
      52.24;38979 B15552.53;41088 B15552.54;45211 B15552.55;45280 B15552.66;41331 B15552.25;41\
      764 B15552.26;45502 B15552.27;45596 B15552.67;45643 B15552.45;45705 B15552.46;45924 B155\
      52.47;46008 B15552.48;45859 B15552.29;46061 B15552.30;46128 B15552.31;46187 B15552.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13319 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1539867) 67108864, degreeTerms% "13319 1;13324 \
    -1;22472 -1;23901 -1;25570 -1;33063 -1;28913 -2;33803 -2;35442 -2;39765 -2;38704 -1;40535 -1;4\
    4135 -1;44553 -1;32521 -1;44889 -1;35571 -1;45052 -1;41109 -2;45288 -2;41812 -2;45613 -2;4572\
    1 -1;46029 -1;46083 -1;46188 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13324 B15552.0;22472 B15552.61;23901 B15552.62;25570 B15552.2;33063 B15552.4;28913 B15552\
      .34;33803 B15552.36;35442 B15552.6;39765 B15552.8;28913 B15552.50;33803 B15552.52;35442 \
      B15552.10;39765 B15552.12;38704 B15552.38;40535 B15552.40;44135 B15552.14;44553 B15552.1\
      6;32521 B15552.58;44889 B15552.63;35571 B15552.18;45052 B15552.20;41109 B15552.64;45288 \
      B15552.70;41812 B15552.22;45613 B15552.24;41109 B15552.65;45288 B15552.71;41812 B15552.2\
      6;45613 B15552.67;45721 B15552.46;46029 B15552.48;46083 B15552.30;46188 B15552.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13319 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1294653) 67108864, degreeTerms% "13319 1;13323 \
    -1;23289 -1;23901 -1;31698 -1;33063 -1;31781 -2;33803 -2;39087 -2;39765 -2;39953 -1;40535 -1;4\
    4441 -1;44553 -1;43882 -1;44889 -1;44945 -1;45052 -1;45247 -2;45288 -2;45533 -2;45613 -2;4594\
    5 -1;46029 -1;46129 -1;46188 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13323 B15552.0;23289 B15552.68;23901 B15552.62;31698 B15552.72;33063 B15552.4;31781 B15552.35;\
    33803 B15552.36;39087 B15552.7;39765 B15552.8;31781 B15552.51;33803 B15552.52;39087 B15552.11;\
    39765 B15552.12;39953 B15552.39;40535 B15552.40;44441 B15552.15;44553 B15552.16;43882 B15552.5\
    9;44889 B15552.63;44945 B15552.73;45052 B15552.20;45247 B15552.43;45288 B15552.70;45533 B15552\
    .23;45613 B15552.24;45247 B15552.55;45288 B15552.71;45533 B15552.27;45613 B15552.67;45945 B155\
    52.47;46029 B15552.48;46129 B15552.31;46188 B15552.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13319 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1299207) 67108864, degreeTerms% "13319 1;13322 \
    -1;24373 -1;25570 -1;31698 -1;33063 -1;32797 -2;35442 -2;39087 -2;39765 -2;44009 -1;44135 -1;4\
    4441 -1;44553 -1;32979 -1;35571 -1;44945 -1;45052 -1;41300 -2;41812 -2;45533 -2;45613 -2;4584\
    5 -1;46083 -1;46129 -1;46188 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13322 B15552.0;24373 B15552.1;25570 B15552.2;31698 B15552.72;33063 B15552.4;32797 B15552.5;354\
    42 B15552.6;39087 B15552.7;39765 B15552.8;32797 B15552.9;35442 B15552.10;39087 B15552.11;3976\
    5 B15552.12;44009 B15552.13;44135 B15552.14;44441 B15552.15;44553 B15552.16;32979 B15552.17;35\
    571 B15552.18;44945 B15552.73;45052 B15552.20;41300 B15552.21;41812 B15552.22;45533 B15552.23;\
    45613 B15552.24;41300 B15552.25;41812 B15552.26;45533 B15552.27;45613 B15552.67;45845 B15552.2\
    9;46083 B15552.30;46129 B15552.31;46188 B15552.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13319 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-905053) 67108864, degreeTerms% "13319 1;13321 -\
    1;26833 -1;28913 -1;31781 -1;33803 -1;32797 -1;35442 -1;39087 -1;39765 -1;38215 -1;38704 -1;39\
    953 -1;40535 -1;44009 -1;44135 -1;44441 -1;44553 -1;39029 -1;41109 -1;45247 -1;45288 -1;41300 \
    -1;41812 -1;45533 -1;45613 -1;45670 -1;45721 -1;45945 -1;46029 -1;45845 -1;46083 -1;46129 -1;4\
    6188 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13321 B15552.69;26833 B15552.33;28913 B15552.34;31781 B15552.35;33803 B15552.36;32797 B15\
      552.5;35442 B15552.6;39087 B15552.7;39765 B15552.8;38215 B15552.37;38704 B15552.38;3995\
      3 B15552.39;40535 B15552.40;44009 B15552.13;44135 B15552.14;44441 B15552.15;44553 B15552\
      .16;39029 B15552.41;41109 B15552.64;45247 B15552.43;45288 B15552.70;41300 B15552.21;4181\
      2 B15552.22;45533 B15552.23;45613 B15552.24;45670 B15552.45;45721 B15552.46;45945 B15552\
      .47;46029 B15552.48;45845 B15552.29;46083 B15552.30;46129 B15552.31;46188 B15552.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-905053) 67108864, degreeTerms% "13319 1;13321 -\
    1;26833 -1;28913 -1;31781 -1;33803 -1;32797 -1;35442 -1;39087 -1;39765 -1;38215 -1;38704 -1;39\
    953 -1;40535 -1;44009 -1;44135 -1;44441 -1;44553 -1;39029 -1;41109 -1;45247 -1;45288 -1;41300 \
    -1;41812 -1;45533 -1;45613 -1;45670 -1;45721 -1;45945 -1;46029 -1;45845 -1;46083 -1;46129 -1;4\
    6188 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13319 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1250123) 67108864, degreeTerms% "13319 1;13320 \
    -1;30936 -1;32521 -1;43882 -1;44889 -1;32979 -1;35571 -1;44945 -1;45052 -1;39029 -2;41109 -2;4\
    5247 -2;45288 -2;41300 -2;41812 -2;45533 -2;45613 -2;45670 -1;45721 -1;45945 -1;46029 -1;4584\
    5 -1;46083 -1;46129 -1;46188 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13320 B15552.0;30936 B15552.57;32521 B15552.58;43882 B15552.59;44889 B15552.63;32979 B155\
      52.17;35571 B15552.18;44945 B15552.73;45052 B15552.20;39029 B15552.41;41109 B15552.64;45\
      247 B15552.43;45288 B15552.70;41300 B15552.21;41812 B15552.22;45533 B15552.23;45613 B155\
      52.24;39029 B15552.53;41109 B15552.65;45247 B15552.55;45288 B15552.71;41300 B15552.25;41\
      812 B15552.26;45533 B15552.27;45613 B15552.67;45670 B15552.45;45721 B15552.46;45945 B155\
      52.47;46029 B15552.48;45845 B15552.29;46083 B15552.30;46129 B15552.31;46188 B15552.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13325 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-790903) 67108864, degreeTerms% "13325 1;13330 -\
    1;22473 -1;23902 -1;25573 -1;33065 -1;28914 -2;33805 -2;35445 -2;39767 -2;38705 -1;40537 -1;44\
    136 -1;44555 -1;32511 -1;44884 -1;35573 -1;45056 -1;41114 -2;45289 -2;41817 -2;45618 -2;45723 \
    -1;46030 -1;46085 -1;46189 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13330 B15552.0;22473 B15552.61;23902 B15552.62;25573 B15552.2;33065 B15552.4;28914 B15552\
      .34;33805 B15552.36;35445 B15552.6;39767 B15552.8;28914 B15552.50;33805 B15552.52;35445 \
      B15552.10;39767 B15552.12;38705 B15552.38;40537 B15552.40;44136 B15552.14;44555 B15552.1\
      6;32511 B15552.58;44884 B15552.63;35573 B15552.18;45056 B15552.20;41114 B15552.64;45289 \
      B15552.74;41817 B15552.22;45618 B15552.24;41114 B15552.65;45289 B15552.56;41817 B15552.2\
      6;45618 B15552.67;45723 B15552.46;46030 B15552.48;46085 B15552.30;46189 B15552.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13325 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-347677) 33554432, degreeTerms% "13325 1;13329 -\
    1;23290 -1;23902 -1;31700 -1;33065 -1;31783 -2;33805 -2;39089 -2;39767 -2;39955 -1;40537 -1;44\
    443 -1;44555 -1;43865 -1;44884 -1;44950 -1;45056 -1;45250 -2;45289 -2;45539 -2;45618 -2;45946 \
    -1;46030 -1;46130 -1;46189 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13329 B15552.0;23290 B15552.68;23902 B15552.62;31700 B15552.72;33065 B15552.4;31783 B15552.35;\
    33805 B15552.36;39089 B15552.7;39767 B15552.8;31783 B15552.51;33805 B15552.52;39089 B15552.11;\
    39767 B15552.12;39955 B15552.39;40537 B15552.40;44443 B15552.15;44555 B15552.16;43865 B15552.5\
    9;44884 B15552.63;44950 B15552.73;45056 B15552.20;45250 B15552.43;45289 B15552.74;45539 B15552\
    .23;45618 B15552.24;45250 B15552.55;45289 B15552.56;45539 B15552.27;45618 B15552.67;45946 B155\
    52.47;46030 B15552.48;46130 B15552.31;46189 B15552.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13325 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1591639) 67108864, degreeTerms% "13325 1;1\
    3328 -1;24379 -1;25573 -1;31700 -1;33065 -1;32806 -2;35445 -2;39089 -2;39767 -2;44010 -1;4\
    4136 -1;44443 -1;44555 -1;32982 -1;35573 -1;44950 -1;45056 -1;41309 -2;41817 -2;45539 -2;4\
    5618 -2;45850 -1;46085 -1;46130 -1;46189 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13328 B15552.0;24379 B15552.1;25573 B15552.2;31700 B15552.72;33065 B15552.4;32806 B15552.5;354\
    45 B15552.6;39089 B15552.7;39767 B15552.8;32806 B15552.9;35445 B15552.10;39089 B15552.11;3976\
    7 B15552.12;44010 B15552.13;44136 B15552.14;44443 B15552.15;44555 B15552.16;32982 B15552.17;35\
    573 B15552.18;44950 B15552.73;45056 B15552.20;41309 B15552.21;41817 B15552.22;45539 B15552.23;\
    45618 B15552.24;41309 B15552.25;41817 B15552.26;45539 B15552.27;45618 B15552.67;45850 B15552.2\
    9;46085 B15552.30;46130 B15552.31;46189 B15552.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13325 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-828265) 67108864, degreeTerms% "13325 1;13\
    327 -1;26834 -1;28914 -1;31783 -1;33805 -1;32806 -1;35445 -1;39089 -1;39767 -1;38216 -1;38\
    705 -1;39955 -1;40537 -1;44010 -1;44136 -1;44443 -1;44555 -1;39009 -1;41114 -1;45250 -1;45\
    289 -1;41309 -1;41817 -1;45539 -1;45618 -1;45672 -1;45723 -1;45946 -1;46030 -1;45850 -1;46\
    085 -1;46130 -1;46189 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13327 B15552.69;26834 B15552.33;28914 B15552.34;31783 B15552.35;33805 B15552.36;32806 B15\
      552.5;35445 B15552.6;39089 B15552.7;39767 B15552.8;38216 B15552.37;38705 B15552.38;3995\
      5 B15552.39;40537 B15552.40;44010 B15552.13;44136 B15552.14;44443 B15552.15;44555 B15552\
      .16;39009 B15552.41;41114 B15552.64;45250 B15552.43;45289 B15552.74;41309 B15552.21;4181\
      7 B15552.22;45539 B15552.23;45618 B15552.24;45672 B15552.45;45723 B15552.46;45946 B15552\
      .47;46030 B15552.48;45850 B15552.29;46085 B15552.30;46130 B15552.31;46189 B15552.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-828265) 67108864, degreeTerms% "13325 1;13\
    327 -1;26834 -1;28914 -1;31783 -1;33805 -1;32806 -1;35445 -1;39089 -1;39767 -1;38216 -1;38\
    705 -1;39955 -1;40537 -1;44010 -1;44136 -1;44443 -1;44555 -1;39009 -1;41114 -1;45250 -1;45\
    289 -1;41309 -1;41817 -1;45539 -1;45618 -1;45672 -1;45723 -1;45946 -1;46030 -1;45850 -1;46\
    085 -1;46130 -1;46189 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13325 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-589441) 67108864, degreeTerms% "13325 1;13326 \
    -1;30906 -1;32511 -1;43865 -1;44884 -1;32982 -1;35573 -1;44950 -1;45056 -1;39009 -2;41114 -2;4\
    5250 -2;45289 -2;41309 -2;41817 -2;45539 -2;45618 -2;45672 -1;45723 -1;45946 -1;46030 -1;4585\
    0 -1;46085 -1;46130 -1;46189 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13326 B15552.0;30906 B15552.57;32511 B15552.58;43865 B15552.59;44884 B15552.63;32982 B155\
      52.17;35573 B15552.18;44950 B15552.73;45056 B15552.20;39009 B15552.41;41114 B15552.64;45\
      250 B15552.43;45289 B15552.74;41309 B15552.21;41817 B15552.22;45539 B15552.23;45618 B155\
      52.24;39009 B15552.53;41114 B15552.65;45250 B15552.55;45289 B15552.56;41309 B15552.25;41\
      817 B15552.26;45539 B15552.27;45618 B15552.67;45672 B15552.45;45723 B15552.46;45946 B155\
      52.47;46030 B15552.48;45850 B15552.29;46085 B15552.30;46130 B15552.31;46189 B15552.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13331 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-505705) 33554432, degreeTerms% "13331 1;13\
    337 -1;22474 -1;23903 -1;25571 -1;33066 -1;28901 -1;33806 -1;35438 -1;39768 -1;28915 -1;33\
    809 -1;35443 -1;39770 -1;38707 -1;40539 -1;44137 -1;44557 -1;32519 -1;44884 -1;35568 -1;45\
    047 -1;41106 -1;45284 -1;41799 -1;45602 -1;41110 -1;45289 -1;41813 -1;45614 -1;45715 -1;46\
    031 -1;46077 -1;46190 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13337 B15552.0;22474 B15552.61;23903 B15552.62;25571 B15552.2;33066 B15552.4;28901 B15552\
      .34;33806 B15552.36;35438 B15552.6;39768 B15552.8;28915 B15552.50;33809 B15552.52;35443 \
      B15552.10;39770 B15552.12;38707 B15552.38;40539 B15552.40;44137 B15552.14;44557 B15552.1\
      6;32519 B15552.58;44884 B15552.60;35568 B15552.18;45047 B15552.20;41106 B15552.64;45284 \
      B15552.70;41799 B15552.22;45602 B15552.24;41110 B15552.65;45289 B15552.71;41813 B15552.2\
      6;45614 B15552.67;45715 B15552.46;46031 B15552.48;46077 B15552.30;46190 B15552.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13331 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-713457) 67108864, degreeTerms% "13331 1;13\
    336 -1;23295 -1;23903 -1;31703 -1;33066 -1;31788 -1;33806 -1;39090 -1;39768 -1;31791 -1;33\
    809 -1;39092 -1;39770 -1;39960 -1;40539 -1;44445 -1;44557 -1;43888 -1;44884 -1;44934 -1;45\
    047 -1;45229 -1;45284 -1;45518 -1;45602 -1;45248 -1;45289 -1;45534 -1;45614 -1;45947 -1;46\
    031 -1;46131 -1;46190 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13336 B15552.0;23295 B15552.68;23903 B15552.62;31703 B15552.72;33066 B15552.4;31788 B15552.35;\
    33806 B15552.36;39090 B15552.7;39768 B15552.8;31791 B15552.51;33809 B15552.52;39092 B15552.11;\
    39770 B15552.12;39960 B15552.39;40539 B15552.40;44445 B15552.15;44557 B15552.16;43888 B15552.5\
    9;44884 B15552.60;44934 B15552.73;45047 B15552.20;45229 B15552.43;45284 B15552.70;45518 B15552\
    .23;45602 B15552.24;45248 B15552.55;45289 B15552.71;45534 B15552.27;45614 B15552.67;45947 B155\
    52.47;46031 B15552.48;46131 B15552.31;46190 B15552.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15584
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15600


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13331 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-201331) 33554432, degreeTerms% "13331 1;13335 -\
    1;24374 -1;25571 -1;31703 -1;33066 -1;32776 -1;35438 -1;39090 -1;39768 -1;32798 -1;35443 -1;39\
    092 -1;39770 -1;44011 -1;44137 -1;44445 -1;44557 -1;32970 -1;35568 -1;44934 -1;45047 -1;41279 \
    -1;41799 -1;45518 -1;45602 -1;41301 -1;41813 -1;45534 -1;45614 -1;45835 -1;46077 -1;46131 -1;4\
    6190 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13335 B15552.0;24374 B15552.1;25571 B15552.2;31703 B15552.72;33066 B15552.4;32776 B15552.5;354\
    38 B15552.6;39090 B15552.7;39768 B15552.8;32798 B15552.9;35443 B15552.10;39092 B15552.11;3977\
    0 B15552.12;44011 B15552.13;44137 B15552.14;44445 B15552.15;44557 B15552.16;32970 B15552.17;35\
    568 B15552.18;44934 B15552.73;45047 B15552.20;41279 B15552.21;41799 B15552.22;45518 B15552.23;\
    45602 B15552.24;41301 B15552.25;41813 B15552.26;45534 B15552.27;45614 B15552.67;45835 B15552.2\
    9;46077 B15552.30;46131 B15552.31;46190 B15552.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13331 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1119067) 67108864, degreeTerms% "13331 1;13\
    334 -1;26791 -1;28901 -1;31788 -1;33806 -1;32776 -1;35438 -1;39090 -1;39768 -1;38218 -1;38\
    707 -1;39960 -1;40539 -1;44011 -1;44137 -1;44445 -1;44557 -1;38975 -1;41106 -1;45229 -1;45\
    284 -1;41279 -1;41799 -1;45518 -1;45602 -1;45664 -1;45715 -1;45947 -1;46031 -1;45835 -1;46\
    077 -1;46131 -1;46190 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13334 B15552.0;26791 B15552.33;28901 B15552.34;31788 B15552.35;33806 B15552.36;32776 B155\
      52.5;35438 B15552.6;39090 B15552.7;39768 B15552.8;38218 B15552.37;38707 B15552.38;39960 \
      B15552.39;40539 B15552.40;44011 B15552.13;44137 B15552.14;44445 B15552.15;44557 B15552.1\
      6;38975 B15552.41;41106 B15552.64;45229 B15552.43;45284 B15552.70;41279 B15552.21;41799 \
      B15552.22;45518 B15552.23;45602 B15552.24;45664 B15552.45;45715 B15552.46;45947 B15552.4\
      7;46031 B15552.48;45835 B15552.29;46077 B15552.30;46131 B15552.31;46190 B15552.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13331 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-843789) 67108864, degreeTerms% "13331 1;13333 -\
    1;26835 -1;28915 -1;31791 -1;33809 -1;32798 -1;35443 -1;39092 -1;39770 -1;38218 -1;38707 -1;39\
    960 -1;40539 -1;44011 -1;44137 -1;44445 -1;44557 -1;39030 -1;41110 -1;45248 -1;45289 -1;41301 \
    -1;41813 -1;45534 -1;45614 -1;45664 -1;45715 -1;45947 -1;46031 -1;45835 -1;46077 -1;46131 -1;4\
    6190 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13333 B15552.0;26835 B15552.49;28915 B15552.50;31791 B15552.51;33809 B15552.52;32798 B15552.9;\
    35443 B15552.10;39092 B15552.11;39770 B15552.12;38218 B15552.37;38707 B15552.38;39960 B15552.3\
    9;40539 B15552.40;44011 B15552.13;44137 B15552.14;44445 B15552.15;44557 B15552.16;39030 B15552\
    .53;41110 B15552.65;45248 B15552.55;45289 B15552.71;41301 B15552.25;41813 B15552.26;45534 B155\
    52.27;45614 B15552.67;45664 B15552.45;45715 B15552.46;45947 B15552.47;46031 B15552.48;45835 B1\
    5552.29;46077 B15552.30;46131 B15552.31;46190 B15552.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13331 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1023537) 67108864, degreeTerms% "13331 1;13\
    332 -1;30934 -1;32519 -1;43888 -1;44884 -1;32970 -1;35568 -1;44934 -1;45047 -1;38975 -1;41\
    106 -1;45229 -1;45284 -1;41279 -1;41799 -1;45518 -1;45602 -1;39030 -1;41110 -1;45248 -1;45\
    289 -1;41301 -1;41813 -1;45534 -1;45614 -1;45664 -1;45715 -1;45947 -1;46031 -1;45835 -1;46\
    077 -1;46131 -1;46190 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13332 B15552.0;30934 B15552.57;32519 B15552.58;43888 B15552.59;44884 B15552.60;32970 B155\
      52.17;35568 B15552.18;44934 B15552.73;45047 B15552.20;38975 B15552.41;41106 B15552.64;45\
      229 B15552.43;45284 B15552.70;41279 B15552.21;41799 B15552.22;45518 B15552.23;45602 B155\
      52.24;39030 B15552.53;41110 B15552.65;45248 B15552.55;45289 B15552.71;41301 B15552.25;41\
      813 B15552.26;45534 B15552.27;45614 B15552.67;45664 B15552.45;45715 B15552.46;45947 B155\
      52.47;46031 B15552.48;45835 B15552.29;46077 B15552.30;46131 B15552.31;46190 B15552.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13338 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-99171) 8388608, degreeTerms% "13338 1;1334\
    3 -1;22475 -1;23904 -1;25574 -1;33068 -1;28906 -2;33807 -2;35444 -2;39772 -2;38706 -1;4053\
    8 -1;44138 -1;44559 -1;32522 -1;44890 -1;35575 -1;45054 -1;41112 -2;45291 -2;41815 -2;4561\
    6 -2;45724 -1;46032 -1;46086 -1;46191 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13343 B15552.0;22475 B15552.61;23904 B15552.62;25574 B15552.2;33068 B15552.4;28906 B15552\
      .34;33807 B15552.36;35444 B15552.6;39772 B15552.8;28906 B15552.50;33807 B15552.52;35444 \
      B15552.10;39772 B15552.12;38706 B15552.38;40538 B15552.40;44138 B15552.14;44559 B15552.1\
      6;32522 B15552.58;44890 B15552.60;35575 B15552.18;45054 B15552.20;41112 B15552.64;45291 \
      B15552.70;41815 B15552.22;45616 B15552.24;41112 B15552.65;45291 B15552.71;41815 B15552.2\
      6;45616 B15552.67;45724 B15552.46;46032 B15552.48;46086 B15552.30;46191 B15552.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13338 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-515571) 33554432, degreeTerms% "13338 1;13342 -\
    1;23296 -1;23904 -1;31707 -1;33068 -1;31789 -2;33807 -2;39094 -2;39772 -2;39959 -1;40538 -1;44\
    447 -1;44559 -1;43889 -1;44890 -1;44949 -1;45054 -1;45242 -2;45291 -2;45536 -2;45616 -2;45948 \
    -1;46032 -1;46132 -1;46191 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13342 B15552.0;23296 B15552.68;23904 B15552.62;31707 B15552.72;33068 B15552.4;31789 B15552.35;\
    33807 B15552.36;39094 B15552.7;39772 B15552.8;31789 B15552.51;33807 B15552.52;39094 B15552.11;\
    39772 B15552.12;39959 B15552.39;40538 B15552.40;44447 B15552.15;44559 B15552.16;43889 B15552.5\
    9;44890 B15552.60;44949 B15552.73;45054 B15552.20;45242 B15552.43;45291 B15552.70;45536 B15552\
    .23;45616 B15552.24;45242 B15552.55;45291 B15552.71;45536 B15552.27;45616 B15552.67;45948 B155\
    52.47;46032 B15552.48;46132 B15552.31;46191 B15552.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13338 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-188561) 33554432, degreeTerms% "13338 1;13341 -\
    1;24380 -1;25574 -1;31707 -1;33068 -1;32801 -2;35444 -2;39094 -2;39772 -2;44013 -1;44138 -1;44\
    447 -1;44559 -1;32986 -1;35575 -1;44949 -1;45054 -1;41307 -2;41815 -2;45536 -2;45616 -2;45852 \
    -1;46086 -1;46132 -1;46191 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13341 B15552.0;24380 B15552.1;25574 B15552.2;31707 B15552.72;33068 B15552.4;32801 B15552.5;354\
    44 B15552.6;39094 B15552.7;39772 B15552.8;32801 B15552.9;35444 B15552.10;39094 B15552.11;3977\
    2 B15552.12;44013 B15552.13;44138 B15552.14;44447 B15552.15;44559 B15552.16;32986 B15552.17;35\
    575 B15552.18;44949 B15552.73;45054 B15552.20;41307 B15552.21;41815 B15552.22;45536 B15552.23;\
    45616 B15552.24;41307 B15552.25;41815 B15552.26;45536 B15552.27;45616 B15552.67;45852 B15552.2\
    9;46086 B15552.30;46132 B15552.31;46191 B15552.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13338 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-499329) 67108864, degreeTerms% "13338 1;13340 -\
    1;26800 -1;28906 -1;31789 -1;33807 -1;32801 -1;35444 -1;39094 -1;39772 -1;38217 -1;38706 -1;39\
    959 -1;40538 -1;44013 -1;44138 -1;44447 -1;44559 -1;38985 -1;41112 -1;45242 -1;45291 -1;41307 \
    -1;41815 -1;45536 -1;45616 -1;45674 -1;45724 -1;45948 -1;46032 -1;45852 -1;46086 -1;46132 -1;4\
    6191 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13340 B15552.69;26800 B15552.33;28906 B15552.34;31789 B15552.35;33807 B15552.36;32801 B15\
      552.5;35444 B15552.6;39094 B15552.7;39772 B15552.8;38217 B15552.37;38706 B15552.38;3995\
      9 B15552.39;40538 B15552.40;44013 B15552.13;44138 B15552.14;44447 B15552.15;44559 B15552\
      .16;38985 B15552.41;41112 B15552.64;45242 B15552.43;45291 B15552.70;41307 B15552.21;4181\
      5 B15552.22;45536 B15552.23;45616 B15552.24;45674 B15552.45;45724 B15552.46;45948 B15552\
      .47;46032 B15552.48;45852 B15552.29;46086 B15552.30;46132 B15552.31;46191 B15552.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-499329) 67108864, degreeTerms% "13338 1;13340 -\
    1;26800 -1;28906 -1;31789 -1;33807 -1;32801 -1;35444 -1;39094 -1;39772 -1;38217 -1;38706 -1;39\
    959 -1;40538 -1;44013 -1;44138 -1;44447 -1;44559 -1;38985 -1;41112 -1;45242 -1;45291 -1;41307 \
    -1;41815 -1;45536 -1;45616 -1;45674 -1;45724 -1;45948 -1;46032 -1;45852 -1;46086 -1;46132 -1;4\
    6191 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13338 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-538147) 67108864, degreeTerms% "13338 1;13339 -\
    1;30937 -1;32522 -1;43889 -1;44890 -1;32986 -1;35575 -1;44949 -1;45054 -1;38985 -2;41112 -2;45\
    242 -2;45291 -2;41307 -2;41815 -2;45536 -2;45616 -2;45674 -1;45724 -1;45948 -1;46032 -1;45852 \
    -1;46086 -1;46132 -1;46191 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13339 B15552.0;30937 B15552.57;32522 B15552.58;43889 B15552.59;44890 B15552.60;32986 B155\
      52.17;35575 B15552.18;44949 B15552.73;45054 B15552.20;38985 B15552.41;41112 B15552.64;45\
      242 B15552.43;45291 B15552.70;41307 B15552.21;41815 B15552.22;45536 B15552.23;45616 B155\
      52.24;38985 B15552.53;41112 B15552.65;45242 B15552.55;45291 B15552.71;41307 B15552.25;41\
      815 B15552.26;45536 B15552.27;45616 B15552.67;45674 B15552.45;45724 B15552.46;45948 B155\
      52.47;46032 B15552.48;45852 B15552.29;46086 B15552.30;46132 B15552.31;46191 B15552.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13344 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2111085) 67108864, degreeTerms% "13344 1;1\
    3349 -1;22476 -1;23905 -1;25583 -1;33074 -1;28916 -2;33816 -2;35454 -2;39780 -2;38709 -1;4\
    0541 -1;44139 -1;44560 -1;32508 -1;44883 -1;35576 -1;45063 -1;41119 -2;45292 -2;41832 -2;4\
    5623 -2;45725 -1;46033 -1;46087 -1;46192 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13349 B15552.0;22476 B15552.61;23905 B15552.62;25583 B15552.2;33074 B15552.4;28916 B15552\
      .34;33816 B15552.36;35454 B15552.6;39780 B15552.8;28916 B15552.50;33816 B15552.52;35454 \
      B15552.10;39780 B15552.12;38709 B15552.38;40541 B15552.40;44139 B15552.14;44560 B15552.1\
      6;32508 B15552.58;44883 B15552.63;35576 B15552.18;45063 B15552.20;41119 B15552.42;45292 \
      B15552.74;41832 B15552.22;45623 B15552.75;41119 B15552.54;45292 B15552.56;41832 B15552.2\
      6;45623 B15552.28;45725 B15552.46;46033 B15552.48;46087 B15552.30;46192 B15552.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13344 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1974107) 67108864, degreeTerms% "13344 1;1\
    3348 -1;23297 -1;23905 -1;31708 -1;33074 -1;31802 -2;33816 -2;39102 -2;39780 -2;39970 -1;4\
    0541 -1;44454 -1;44560 -1;43863 -1;44883 -1;44962 -1;45063 -1;45259 -2;45292 -2;45560 -2;4\
    5623 -2;45949 -1;46033 -1;46133 -1;46192 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13348 B15552.0;23297 B15552.68;23905 B15552.62;31708 B15552.72;33074 B15552.4;31802 B15552.35;\
    33816 B15552.36;39102 B15552.7;39780 B15552.8;31802 B15552.51;33816 B15552.52;39102 B15552.11;\
    39780 B15552.12;39970 B15552.39;40541 B15552.40;44454 B15552.15;44560 B15552.16;43863 B15552.5\
    9;44883 B15552.63;44962 B15552.73;45063 B15552.20;45259 B15552.43;45292 B15552.74;45560 B15552\
    .23;45623 B15552.75;45259 B15552.55;45292 B15552.56;45560 B15552.27;45623 B15552.28;45949 B155\
    52.47;46033 B15552.48;46133 B15552.31;46192 B15552.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13344 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-936247) 33554432, degreeTerms% "13344 1;13347 \
    -1;24409 -1;25583 -1;31708 -1;33074 -1;32851 -2;35454 -2;39102 -2;39780 -2;44015 -1;44139 -1;4\
    4454 -1;44560 -1;33000 -1;35576 -1;44962 -1;45063 -1;41354 -2;41832 -2;45560 -2;45623 -2;4587\
    7 -1;46087 -1;46133 -1;46192 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13347 B15552.0;24409 B15552.1;25583 B15552.2;31708 B15552.72;33074 B15552.4;32851 B15552.5;354\
    54 B15552.6;39102 B15552.7;39780 B15552.8;32851 B15552.9;35454 B15552.10;39102 B15552.11;3978\
    0 B15552.12;44015 B15552.13;44139 B15552.14;44454 B15552.15;44560 B15552.16;33000 B15552.17;35\
    576 B15552.18;44962 B15552.73;45063 B15552.20;41354 B15552.21;41832 B15552.22;45560 B15552.23;\
    45623 B15552.75;41354 B15552.25;41832 B15552.26;45560 B15552.27;45623 B15552.28;45877 B15552.2\
    9;46087 B15552.30;46133 B15552.31;46192 B15552.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13344 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-621723) 33554432, degreeTerms% "13344 1;13\
    346 -1;26836 -1;28916 -1;31802 -1;33816 -1;32851 -1;35454 -1;39102 -1;39780 -1;38220 -1;38\
    709 -1;39970 -1;40541 -1;44015 -1;44139 -1;44454 -1;44560 -1;39004 -1;41119 -1;45259 -1;45\
    292 -1;41354 -1;41832 -1;45560 -1;45623 -1;45679 -1;45725 -1;45949 -1;46033 -1;45877 -1;46\
    087 -1;46133 -1;46192 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13346 B15552.69;26836 B15552.33;28916 B15552.34;31802 B15552.35;33816 B15552.36;32851 B15\
      552.5;35454 B15552.6;39102 B15552.7;39780 B15552.8;38220 B15552.37;38709 B15552.38;3997\
      0 B15552.39;40541 B15552.40;44015 B15552.13;44139 B15552.14;44454 B15552.15;44560 B15552\
      .16;39004 B15552.41;41119 B15552.42;45259 B15552.43;45292 B15552.74;41354 B15552.21;4183\
      2 B15552.22;45560 B15552.23;45623 B15552.75;45679 B15552.45;45725 B15552.46;45949 B15552\
      .47;46033 B15552.48;45877 B15552.29;46087 B15552.30;46133 B15552.31;46192 B15552.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-621723) 33554432, degreeTerms% "13344 1;13\
    346 -1;26836 -1;28916 -1;31802 -1;33816 -1;32851 -1;35454 -1;39102 -1;39780 -1;38220 -1;38\
    709 -1;39970 -1;40541 -1;44015 -1;44139 -1;44454 -1;44560 -1;39004 -1;41119 -1;45259 -1;45\
    292 -1;41354 -1;41832 -1;45560 -1;45623 -1;45679 -1;45725 -1;45949 -1;46033 -1;45877 -1;46\
    087 -1;46133 -1;46192 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13344 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1182233) 33554432, degreeTerms% "13344 1;1\
    3345 -1;30900 -1;32508 -1;43863 -1;44883 -1;33000 -1;35576 -1;44962 -1;45063 -1;39004 -2;4\
    1119 -2;45259 -2;45292 -2;41354 -2;41832 -2;45560 -2;45623 -2;45679 -1;45725 -1;45949 -1;4\
    6033 -1;45877 -1;46087 -1;46133 -1;46192 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13345 B15552.0;30900 B15552.57;32508 B15552.58;43863 B15552.59;44883 B15552.63;33000 B155\
      52.17;35576 B15552.18;44962 B15552.73;45063 B15552.20;39004 B15552.41;41119 B15552.42;45\
      259 B15552.43;45292 B15552.74;41354 B15552.21;41832 B15552.22;45560 B15552.23;45623 B155\
      52.75;39004 B15552.53;41119 B15552.54;45259 B15552.55;45292 B15552.56;41354 B15552.25;41\
      832 B15552.26;45560 B15552.27;45623 B15552.28;45679 B15552.45;45725 B15552.46;45949 B155\
      52.47;46033 B15552.48;45877 B15552.29;46087 B15552.30;46133 B15552.31;46192 B15552.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15600
end
end
