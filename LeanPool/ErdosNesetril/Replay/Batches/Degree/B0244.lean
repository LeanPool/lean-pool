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
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0244 -/
section
/- ENReplay.Batches.Degree.B0244 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15616


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13350 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-558627) 16777216, degreeTerms% "13350 1;13356 -\
    1;22477 -1;23907 -1;25578 -1;33075 -1;28902 -1;33817 -1;35441 -1;39781 -1;28917 -1;33820 -1;35\
    450 -1;39783 -1;38711 -1;40543 -1;44140 -1;44562 -1;32510 -1;44887 -1;35569 -1;45051 -1;41108 \
    -1;45287 -1;41804 -1;45608 -1;41118 -1;45295 -1;41822 -1;45622 -1;45717 -1;46034 -1;46079 -1;4\
    6193 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13356 B15552.0;22477 B15552.61;23907 B15552.62;25578 B15552.2;33075 B15552.4;28902 B15552\
      .34;33817 B15552.36;35441 B15552.6;39781 B15552.8;28917 B15552.50;33820 B15552.52;35450 \
      B15552.10;39783 B15552.12;38711 B15552.38;40543 B15552.40;44140 B15552.14;44562 B15552.1\
      6;32510 B15552.58;44887 B15552.63;35569 B15552.18;45051 B15552.20;41108 B15552.42;45287 \
      B15552.44;41804 B15552.22;45608 B15552.24;41118 B15552.65;45295 B15552.71;41822 B15552.2\
      6;45622 B15552.67;45717 B15552.46;46034 B15552.48;46079 B15552.30;46193 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13350 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-206383) 16777216, degreeTerms% "13350 1;13355 -\
    1;23302 -1;23907 -1;31711 -1;33075 -1;31807 -1;33817 -1;39103 -1;39781 -1;31810 -1;33820 -1;39\
    105 -1;39783 -1;39975 -1;40543 -1;44456 -1;44562 -1;43871 -1;44887 -1;44942 -1;45051 -1;45232 \
    -1;45287 -1;45524 -1;45608 -1;45254 -1;45295 -1;45545 -1;45622 -1;45950 -1;46034 -1;46134 -1;4\
    6193 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13355 B15552.0;23302 B15552.68;23907 B15552.62;31711 B15552.72;33075 B15552.4;31807 B15552.35;\
    33817 B15552.36;39103 B15552.7;39781 B15552.8;31810 B15552.51;33820 B15552.52;39105 B15552.11;\
    39783 B15552.12;39975 B15552.39;40543 B15552.40;44456 B15552.15;44562 B15552.16;43871 B15552.5\
    9;44887 B15552.63;44942 B15552.73;45051 B15552.20;45232 B15552.43;45287 B15552.44;45524 B15552\
    .23;45608 B15552.24;45254 B15552.55;45295 B15552.71;45545 B15552.27;45622 B15552.67;45950 B155\
    52.47;46034 B15552.48;46134 B15552.31;46193 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13350 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1264279) 67108864, degreeTerms% "13350 1;13\
    354 -1;24388 -1;25578 -1;31711 -1;33075 -1;32785 -1;35441 -1;39103 -1;39781 -1;32815 -1;35\
    450 -1;39105 -1;39783 -1;44016 -1;44140 -1;44456 -1;44562 -1;32973 -1;35569 -1;44942 -1;45\
    051 -1;41288 -1;41804 -1;45524 -1;45608 -1;41318 -1;41822 -1;45545 -1;45622 -1;45841 -1;46\
    079 -1;46134 -1;46193 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13354 B15552.0;24388 B15552.1;25578 B15552.2;31711 B15552.72;33075 B15552.4;32785 B15552.5;354\
    41 B15552.6;39103 B15552.7;39781 B15552.8;32815 B15552.9;35450 B15552.10;39105 B15552.11;3978\
    3 B15552.12;44016 B15552.13;44140 B15552.14;44456 B15552.15;44562 B15552.16;32973 B15552.17;35\
    569 B15552.18;44942 B15552.73;45051 B15552.20;41288 B15552.21;41804 B15552.22;45524 B15552.23;\
    45608 B15552.24;41318 B15552.25;41822 B15552.26;45545 B15552.27;45622 B15552.67;45841 B15552.2\
    9;46079 B15552.30;46134 B15552.31;46193 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13350 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1264033) 67108864, degreeTerms% "13350 1;13\
    353 -1;26792 -1;28902 -1;31807 -1;33817 -1;32785 -1;35441 -1;39103 -1;39781 -1;38222 -1;38\
    711 -1;39975 -1;40543 -1;44016 -1;44140 -1;44456 -1;44562 -1;38970 -1;41108 -1;45232 -1;45\
    287 -1;41288 -1;41804 -1;45524 -1;45608 -1;45666 -1;45717 -1;45950 -1;46034 -1;45841 -1;46\
    079 -1;46134 -1;46193 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13353 B15552.0;26792 B15552.33;28902 B15552.34;31807 B15552.35;33817 B15552.36;32785 B155\
      52.5;35441 B15552.6;39103 B15552.7;39781 B15552.8;38222 B15552.37;38711 B15552.38;39975 \
      B15552.39;40543 B15552.40;44016 B15552.13;44140 B15552.14;44456 B15552.15;44562 B15552.1\
      6;38970 B15552.41;41108 B15552.42;45232 B15552.43;45287 B15552.44;41288 B15552.21;41804 \
      B15552.22;45524 B15552.23;45608 B15552.24;45666 B15552.45;45717 B15552.46;45950 B15552.4\
      7;46034 B15552.48;45841 B15552.29;46079 B15552.30;46134 B15552.31;46193 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13350 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-118483) 8388608, degreeTerms% "13350 1;1335\
    2 -1;26837 -1;28917 -1;31810 -1;33820 -1;32815 -1;35450 -1;39105 -1;39783 -1;38222 -1;3871\
    1 -1;39975 -1;40543 -1;44016 -1;44140 -1;44456 -1;44562 -1;39010 -1;41118 -1;45254 -1;4529\
    5 -1;41318 -1;41822 -1;45545 -1;45622 -1;45666 -1;45717 -1;45950 -1;46034 -1;45841 -1;4607\
    9 -1;46134 -1;46193 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13352 B15552.0;26837 B15552.49;28917 B15552.50;31810 B15552.51;33820 B15552.52;32815 B15552.9;\
    35450 B15552.10;39105 B15552.11;39783 B15552.12;38222 B15552.37;38711 B15552.38;39975 B15552.3\
    9;40543 B15552.40;44016 B15552.13;44140 B15552.14;44456 B15552.15;44562 B15552.16;39010 B15552\
    .53;41118 B15552.65;45254 B15552.55;45295 B15552.71;41318 B15552.25;41822 B15552.26;45545 B155\
    52.27;45622 B15552.67;45666 B15552.45;45717 B15552.46;45950 B15552.47;46034 B15552.48;45841 B1\
    5552.29;46079 B15552.30;46134 B15552.31;46193 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13350 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-245485) 16777216, degreeTerms% "13350 1;13351 -\
    1;30905 -1;32510 -1;43871 -1;44887 -1;32973 -1;35569 -1;44942 -1;45051 -1;38970 -1;41108 -1;45\
    232 -1;45287 -1;41288 -1;41804 -1;45524 -1;45608 -1;39010 -1;41118 -1;45254 -1;45295 -1;41318 \
    -1;41822 -1;45545 -1;45622 -1;45666 -1;45717 -1;45950 -1;46034 -1;45841 -1;46079 -1;46134 -1;4\
    6193 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13351 B15552.0;30905 B15552.57;32510 B15552.58;43871 B15552.59;44887 B15552.63;32973 B155\
      52.17;35569 B15552.18;44942 B15552.73;45051 B15552.20;38970 B15552.41;41108 B15552.42;45\
      232 B15552.43;45287 B15552.44;41288 B15552.21;41804 B15552.22;45524 B15552.23;45608 B155\
      52.24;39010 B15552.53;41118 B15552.65;45254 B15552.55;45295 B15552.71;41318 B15552.25;41\
      822 B15552.26;45545 B15552.27;45622 B15552.67;45666 B15552.45;45717 B15552.46;45950 B155\
      52.47;46034 B15552.48;45841 B15552.29;46079 B15552.30;46134 B15552.31;46193 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13357 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-554573) 67108864, degreeTerms% "13357 1;13362 -\
    1;22478 -1;23908 -1;25584 -1;33077 -1;28907 -2;33818 -2;35453 -2;39785 -2;38710 -1;40542 -1;44\
    141 -1;44563 -1;32512 -1;44888 -1;35578 -1;45060 -1;41117 -2;45294 -2;41829 -2;45624 -2;45726 \
    -1;46035 -1;46088 -1;46194 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13362 B15552.0;22478 B15552.61;23908 B15552.62;25584 B15552.2;33077 B15552.4;28907 B15552\
      .34;33818 B15552.36;35453 B15552.6;39785 B15552.8;28907 B15552.50;33818 B15552.52;35453 \
      B15552.10;39785 B15552.12;38710 B15552.38;40542 B15552.40;44141 B15552.14;44563 B15552.1\
      6;32512 B15552.58;44888 B15552.63;35578 B15552.18;45060 B15552.20;41117 B15552.42;45294 \
      B15552.44;41829 B15552.22;45624 B15552.24;41117 B15552.54;45294 B15552.66;41829 B15552.2\
      6;45624 B15552.67;45726 B15552.46;46035 B15552.48;46088 B15552.30;46194 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13357 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-542341) 67108864, degreeTerms% "13357 1;13361 -\
    1;23303 -1;23908 -1;31715 -1;33077 -1;31808 -2;33818 -2;39107 -2;39785 -2;39974 -1;40542 -1;44\
    458 -1;44563 -1;43872 -1;44888 -1;44960 -1;45060 -1;45245 -2;45294 -2;45554 -2;45624 -2;45951 \
    -1;46035 -1;46135 -1;46194 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13361 B15552.0;23303 B15552.68;23908 B15552.62;31715 B15552.72;33077 B15552.4;31808 B15552.35;\
    33818 B15552.36;39107 B15552.7;39785 B15552.8;31808 B15552.51;33818 B15552.52;39107 B15552.11;\
    39785 B15552.12;39974 B15552.39;40542 B15552.40;44458 B15552.15;44563 B15552.16;43872 B15552.5\
    9;44888 B15552.63;44960 B15552.73;45060 B15552.20;45245 B15552.43;45294 B15552.44;45554 B15552\
    .23;45624 B15552.24;45245 B15552.55;45294 B15552.66;45554 B15552.27;45624 B15552.67;45951 B155\
    52.47;46035 B15552.48;46135 B15552.31;46194 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13357 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-926939) 67108864, degreeTerms% "13357 1;13360 -\
    1;24410 -1;25584 -1;31715 -1;33077 -1;32836 -2;35453 -2;39107 -2;39785 -2;44018 -1;44141 -1;44\
    458 -1;44563 -1;33004 -1;35578 -1;44960 -1;45060 -1;41351 -2;41829 -2;45554 -2;45624 -2;45879 \
    -1;46088 -1;46135 -1;46194 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13360 B15552.0;24410 B15552.1;25584 B15552.2;31715 B15552.72;33077 B15552.4;32836 B15552.5;354\
    53 B15552.6;39107 B15552.7;39785 B15552.8;32836 B15552.9;35453 B15552.10;39107 B15552.11;3978\
    5 B15552.12;44018 B15552.13;44141 B15552.14;44458 B15552.15;44563 B15552.16;33004 B15552.17;35\
    578 B15552.18;44960 B15552.73;45060 B15552.20;41351 B15552.21;41829 B15552.22;45554 B15552.23;\
    45624 B15552.24;41351 B15552.25;41829 B15552.26;45554 B15552.27;45624 B15552.67;45879 B15552.2\
    9;46088 B15552.30;46135 B15552.31;46194 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13357 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-492703) 67108864, degreeTerms% "13357 1;13359 -\
    1;26801 -1;28907 -1;31808 -1;33818 -1;32836 -1;35453 -1;39107 -1;39785 -1;38221 -1;38710 -1;39\
    974 -1;40542 -1;44018 -1;44141 -1;44458 -1;44563 -1;38980 -1;41117 -1;45245 -1;45294 -1;41351 \
    -1;41829 -1;45554 -1;45624 -1;45681 -1;45726 -1;45951 -1;46035 -1;45879 -1;46088 -1;46135 -1;4\
    6194 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13359 B15552.69;26801 B15552.33;28907 B15552.34;31808 B15552.35;33818 B15552.36;32836 B15\
      552.5;35453 B15552.6;39107 B15552.7;39785 B15552.8;38221 B15552.37;38710 B15552.38;3997\
      4 B15552.39;40542 B15552.40;44018 B15552.13;44141 B15552.14;44458 B15552.15;44563 B15552\
      .16;38980 B15552.41;41117 B15552.42;45245 B15552.43;45294 B15552.44;41351 B15552.21;4182\
      9 B15552.22;45554 B15552.23;45624 B15552.24;45681 B15552.45;45726 B15552.46;45951 B15552\
      .47;46035 B15552.48;45879 B15552.29;46088 B15552.30;46135 B15552.31;46194 B15552.32"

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
noncomputable def row10 : WeightedRow := ⟨mkRat (-492703) 67108864, degreeTerms% "13357 1;13\
    359 -1;26801 -1;28907 -1;31808 -1;33818 -1;32836 -1;35453 -1;39107 -1;39785 -1;38221 -1;38\
    710 -1;39974 -1;40542 -1;44018 -1;44141 -1;44458 -1;44563 -1;38980 -1;41117 -1;45245 -1;45\
    294 -1;41351 -1;41829 -1;45554 -1;45624 -1;45681 -1;45726 -1;45951 -1;46035 -1;45879 -1;46\
    088 -1;46135 -1;46194 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13357 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-552331) 67108864, degreeTerms% "13357 1;13358 \
    -1;30907 -1;32512 -1;43872 -1;44888 -1;33004 -1;35578 -1;44960 -1;45060 -1;38980 -2;41117 -2;4\
    5245 -2;45294 -2;41351 -2;41829 -2;45554 -2;45624 -2;45681 -1;45726 -1;45951 -1;46035 -1;4587\
    9 -1;46088 -1;46135 -1;46194 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13358 B15552.0;30907 B15552.57;32512 B15552.58;43872 B15552.59;44888 B15552.63;33004 B155\
      52.17;35578 B15552.18;44960 B15552.73;45060 B15552.20;38980 B15552.41;41117 B15552.42;45\
      245 B15552.43;45294 B15552.44;41351 B15552.21;41829 B15552.22;45554 B15552.23;45624 B155\
      52.24;38980 B15552.53;41117 B15552.54;45245 B15552.55;45294 B15552.66;41351 B15552.25;41\
      829 B15552.26;45554 B15552.27;45624 B15552.67;45681 B15552.45;45726 B15552.46;45951 B155\
      52.47;46035 B15552.48;45879 B15552.29;46088 B15552.30;46135 B15552.31;46194 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13363 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1113859) 67108864, degreeTerms% "13363 1;1\
    3369 -1;22479 -1;23909 -1;25575 -1;33078 -1;28898 -1;33821 -1;35437 -1;39786 -1;28918 -1;3\
    3830 -1;35446 -1;39795 -1;38716 -1;40546 -1;44142 -1;44567 -1;32517 -1;44883 -1;35566 -1;4\
    5046 -1;41105 -1;45283 -1;41797 -1;45600 -1;41115 -1;45292 -1;41818 -1;45619 -1;45713 -1;4\
    6036 -1;46075 -1;46195 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13369 B15552.0;22479 B15552.61;23909 B15552.62;25575 B15552.2;33078 B15552.4;28898 B15552\
      .34;33821 B15552.36;35437 B15552.6;39786 B15552.8;28918 B15552.50;33830 B15552.52;35446 \
      B15552.10;39795 B15552.12;38716 B15552.38;40546 B15552.40;44142 B15552.14;44567 B15552.1\
      6;32517 B15552.58;44883 B15552.60;35566 B15552.18;45046 B15552.20;41105 B15552.64;45283 \
      B15552.44;41797 B15552.22;45600 B15552.24;41115 B15552.65;45292 B15552.71;41818 B15552.2\
      6;45619 B15552.67;45713 B15552.46;46036 B15552.48;46075 B15552.30;46195 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13363 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-668371) 33554432, degreeTerms% "13363 1;13\
    368 -1;23324 -1;23909 -1;31720 -1;33078 -1;31837 -1;33821 -1;39108 -1;39786 -1;31846 -1;33\
    830 -1;39117 -1;39795 -1;39998 -1;40546 -1;44463 -1;44567 -1;43917 -1;44883 -1;44933 -1;45\
    046 -1;45226 -1;45283 -1;45516 -1;45600 -1;45252 -1;45292 -1;45540 -1;45619 -1;45952 -1;46\
    036 -1;46136 -1;46195 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13368 B15552.0;23324 B15552.68;23909 B15552.62;31720 B15552.72;33078 B15552.4;31837 B15552.35;\
    33821 B15552.36;39108 B15552.7;39786 B15552.8;31846 B15552.51;33830 B15552.52;39117 B15552.11;\
    39795 B15552.12;39998 B15552.39;40546 B15552.40;44463 B15552.15;44567 B15552.16;43917 B15552.5\
    9;44883 B15552.60;44933 B15552.73;45046 B15552.20;45226 B15552.43;45283 B15552.44;45516 B15552\
    .23;45600 B15552.24;45252 B15552.55;45292 B15552.71;45540 B15552.27;45619 B15552.67;45952 B155\
    52.47;46036 B15552.48;46136 B15552.31;46195 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13363 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-232905) 16777216, degreeTerms% "13363 1;13\
    367 -1;24381 -1;25575 -1;31720 -1;33078 -1;32774 -1;35437 -1;39108 -1;39786 -1;32807 -1;35\
    446 -1;39117 -1;39795 -1;44020 -1;44142 -1;44463 -1;44567 -1;32968 -1;35566 -1;44933 -1;45\
    046 -1;41277 -1;41797 -1;45516 -1;45600 -1;41310 -1;41818 -1;45540 -1;45619 -1;45833 -1;46\
    075 -1;46136 -1;46195 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13367 B15552.0;24381 B15552.1;25575 B15552.2;31720 B15552.72;33078 B15552.4;32774 B15552.5;354\
    37 B15552.6;39108 B15552.7;39786 B15552.8;32807 B15552.9;35446 B15552.10;39117 B15552.11;3979\
    5 B15552.12;44020 B15552.13;44142 B15552.14;44463 B15552.15;44567 B15552.16;32968 B15552.17;35\
    566 B15552.18;44933 B15552.73;45046 B15552.20;41277 B15552.21;41797 B15552.22;45516 B15552.23;\
    45600 B15552.24;41310 B15552.25;41818 B15552.26;45540 B15552.27;45619 B15552.67;45833 B15552.2\
    9;46075 B15552.30;46136 B15552.31;46195 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13363 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1042197) 67108864, degreeTerms% "13363 1;1\
    3366 -1;26784 -1;28898 -1;31837 -1;33821 -1;32774 -1;35437 -1;39108 -1;39786 -1;38227 -1;3\
    8716 -1;39998 -1;40546 -1;44020 -1;44142 -1;44463 -1;44567 -1;38966 -1;41105 -1;45226 -1;4\
    5283 -1;41277 -1;41797 -1;45516 -1;45600 -1;45662 -1;45713 -1;45952 -1;46036 -1;45833 -1;4\
    6075 -1;46136 -1;46195 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13366 B15552.0;26784 B15552.33;28898 B15552.34;31837 B15552.35;33821 B15552.36;32774 B155\
      52.5;35437 B15552.6;39108 B15552.7;39786 B15552.8;38227 B15552.37;38716 B15552.38;39998 \
      B15552.39;40546 B15552.40;44020 B15552.13;44142 B15552.14;44463 B15552.15;44567 B15552.1\
      6;38966 B15552.41;41105 B15552.64;45226 B15552.43;45283 B15552.44;41277 B15552.21;41797 \
      B15552.22;45516 B15552.23;45600 B15552.24;45662 B15552.45;45713 B15552.46;45952 B15552.4\
      7;46036 B15552.48;45833 B15552.29;46075 B15552.30;46136 B15552.31;46195 B15552.32"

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

end EN.Certificate.ReplayDegreeRows.Rows15616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15632


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13363 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-65093) 4194304, degreeTerms% "13363 1;1336\
    5 -1;26838 -1;28918 -1;31846 -1;33830 -1;32807 -1;35446 -1;39117 -1;39795 -1;38227 -1;3871\
    6 -1;39998 -1;40546 -1;44020 -1;44142 -1;44463 -1;44567 -1;39031 -1;41115 -1;45252 -1;4529\
    2 -1;41310 -1;41818 -1;45540 -1;45619 -1;45662 -1;45713 -1;45952 -1;46036 -1;45833 -1;4607\
    5 -1;46136 -1;46195 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13365 B15552.0;26838 B15552.49;28918 B15552.50;31846 B15552.51;33830 B15552.52;32807 B15552.9;\
    35446 B15552.10;39117 B15552.11;39795 B15552.12;38227 B15552.37;38716 B15552.38;39998 B15552.3\
    9;40546 B15552.40;44020 B15552.13;44142 B15552.14;44463 B15552.15;44567 B15552.16;39031 B15552\
    .53;41115 B15552.65;45252 B15552.55;45292 B15552.71;41310 B15552.25;41818 B15552.26;45540 B155\
    52.27;45619 B15552.67;45662 B15552.45;45713 B15552.46;45952 B15552.47;46036 B15552.48;45833 B1\
    5552.29;46075 B15552.30;46136 B15552.31;46195 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13363 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1301927) 67108864, degreeTerms% "13363 1;13\
    364 -1;30932 -1;32517 -1;43917 -1;44883 -1;32968 -1;35566 -1;44933 -1;45046 -1;38966 -1;41\
    105 -1;45226 -1;45283 -1;41277 -1;41797 -1;45516 -1;45600 -1;39031 -1;41115 -1;45252 -1;45\
    292 -1;41310 -1;41818 -1;45540 -1;45619 -1;45662 -1;45713 -1;45952 -1;46036 -1;45833 -1;46\
    075 -1;46136 -1;46195 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13364 B15552.0;30932 B15552.57;32517 B15552.58;43917 B15552.59;44883 B15552.60;32968 B155\
      52.17;35566 B15552.18;44933 B15552.73;45046 B15552.20;38966 B15552.41;41105 B15552.64;45\
      226 B15552.43;45283 B15552.44;41277 B15552.21;41797 B15552.22;45516 B15552.23;45600 B155\
      52.24;39031 B15552.53;41115 B15552.65;45252 B15552.55;45292 B15552.71;41310 B15552.25;41\
      818 B15552.26;45540 B15552.27;45619 B15552.67;45662 B15552.45;45713 B15552.46;45952 B155\
      52.47;46036 B15552.48;45833 B15552.29;46075 B15552.30;46136 B15552.31;46195 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13370 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1485303) 67108864, degreeTerms% "13370 1;13375 \
    -1;22480 -1;23910 -1;25576 -1;33079 -1;28903 -2;33824 -2;35439 -2;39788 -2;38718 -1;40548 -1;4\
    4143 -1;44568 -1;32518 -1;44885 -1;35567 -1;45048 -1;41107 -2;45285 -2;41800 -2;45603 -2;4571\
    4 -1;46037 -1;46076 -1;46196 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13375 B15552.0;22480 B15552.61;23910 B15552.62;25576 B15552.2;33079 B15552.4;28903 B15552\
      .34;33824 B15552.36;35439 B15552.6;39788 B15552.8;28903 B15552.50;33824 B15552.52;35439 \
      B15552.10;39788 B15552.12;38718 B15552.38;40548 B15552.40;44143 B15552.14;44568 B15552.1\
      6;32518 B15552.58;44885 B15552.60;35567 B15552.18;45048 B15552.20;41107 B15552.64;45285 \
      B15552.70;41800 B15552.22;45603 B15552.24;41107 B15552.65;45285 B15552.71;41800 B15552.2\
      6;45603 B15552.67;45714 B15552.46;46037 B15552.48;46076 B15552.30;46196 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13370 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1794521) 67108864, degreeTerms% "13370 1;13374 \
    -1;23325 -1;23910 -1;31721 -1;33079 -1;31840 -2;33824 -2;39110 -2;39788 -2;40000 -1;40548 -1;4\
    4464 -1;44568 -1;43918 -1;44885 -1;44936 -1;45048 -1;45230 -2;45285 -2;45519 -2;45603 -2;4595\
    3 -1;46037 -1;46137 -1;46196 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13374 B15552.0;23325 B15552.68;23910 B15552.62;31721 B15552.72;33079 B15552.4;31840 B15552.35;\
    33824 B15552.36;39110 B15552.7;39788 B15552.8;31840 B15552.51;33824 B15552.52;39110 B15552.11;\
    39788 B15552.12;40000 B15552.39;40548 B15552.40;44464 B15552.15;44568 B15552.16;43918 B15552.5\
    9;44885 B15552.60;44936 B15552.73;45048 B15552.20;45230 B15552.43;45285 B15552.70;45519 B15552\
    .23;45603 B15552.24;45230 B15552.55;45285 B15552.71;45519 B15552.27;45603 B15552.67;45953 B155\
    52.47;46037 B15552.48;46137 B15552.31;46196 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13370 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1509053) 67108864, degreeTerms% "13370 1;13373 \
    -1;24382 -1;25576 -1;31721 -1;33079 -1;32777 -2;35439 -2;39110 -2;39788 -2;44021 -1;44143 -1;4\
    4464 -1;44568 -1;32969 -1;35567 -1;44936 -1;45048 -1;41280 -2;41800 -2;45519 -2;45603 -2;4583\
    4 -1;46076 -1;46137 -1;46196 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13373 B15552.0;24382 B15552.1;25576 B15552.2;31721 B15552.72;33079 B15552.4;32777 B15552.5;354\
    39 B15552.6;39110 B15552.7;39788 B15552.8;32777 B15552.9;35439 B15552.10;39110 B15552.11;3978\
    8 B15552.12;44021 B15552.13;44143 B15552.14;44464 B15552.15;44568 B15552.16;32969 B15552.17;35\
    567 B15552.18;44936 B15552.73;45048 B15552.20;41280 B15552.21;41800 B15552.22;45519 B15552.23;\
    45603 B15552.24;41280 B15552.25;41800 B15552.26;45519 B15552.27;45603 B15552.67;45834 B15552.2\
    9;46076 B15552.30;46137 B15552.31;46196 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13370 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1048187) 67108864, degreeTerms% "13370 1;13\
    372 -1;26793 -1;28903 -1;31840 -1;33824 -1;32777 -1;35439 -1;39110 -1;39788 -1;38229 -1;38\
    718 -1;40000 -1;40548 -1;44021 -1;44143 -1;44464 -1;44568 -1;38976 -1;41107 -1;45230 -1;45\
    285 -1;41280 -1;41800 -1;45519 -1;45603 -1;45663 -1;45714 -1;45953 -1;46037 -1;45834 -1;46\
    076 -1;46137 -1;46196 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13372 B15552.69;26793 B15552.33;28903 B15552.34;31840 B15552.35;33824 B15552.36;32777 B15\
      552.5;35439 B15552.6;39110 B15552.7;39788 B15552.8;38229 B15552.37;38718 B15552.38;4000\
      0 B15552.39;40548 B15552.40;44021 B15552.13;44143 B15552.14;44464 B15552.15;44568 B15552\
      .16;38976 B15552.41;41107 B15552.64;45230 B15552.43;45285 B15552.70;41280 B15552.21;4180\
      0 B15552.22;45519 B15552.23;45603 B15552.24;45663 B15552.45;45714 B15552.46;45953 B15552\
      .47;46037 B15552.48;45834 B15552.29;46076 B15552.30;46137 B15552.31;46196 B15552.32"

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
noncomputable def row6 : WeightedRow := ⟨mkRat (-1048187) 67108864, degreeTerms% "13370 1;13\
    372 -1;26793 -1;28903 -1;31840 -1;33824 -1;32777 -1;35439 -1;39110 -1;39788 -1;38229 -1;38\
    718 -1;40000 -1;40548 -1;44021 -1;44143 -1;44464 -1;44568 -1;38976 -1;41107 -1;45230 -1;45\
    285 -1;41280 -1;41800 -1;45519 -1;45603 -1;45663 -1;45714 -1;45953 -1;46037 -1;45834 -1;46\
    076 -1;46137 -1;46196 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13370 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-390463) 16777216, degreeTerms% "13370 1;13371 -\
    1;30933 -1;32518 -1;43918 -1;44885 -1;32969 -1;35567 -1;44936 -1;45048 -1;38976 -2;41107 -2;45\
    230 -2;45285 -2;41280 -2;41800 -2;45519 -2;45603 -2;45663 -1;45714 -1;45953 -1;46037 -1;45834 \
    -1;46076 -1;46137 -1;46196 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13371 B15552.0;30933 B15552.57;32518 B15552.58;43918 B15552.59;44885 B15552.60;32969 B155\
      52.17;35567 B15552.18;44936 B15552.73;45048 B15552.20;38976 B15552.41;41107 B15552.64;45\
      230 B15552.43;45285 B15552.70;41280 B15552.21;41800 B15552.22;45519 B15552.23;45603 B155\
      52.24;38976 B15552.53;41107 B15552.65;45230 B15552.55;45285 B15552.71;41280 B15552.25;41\
      800 B15552.26;45519 B15552.27;45603 B15552.67;45663 B15552.45;45714 B15552.46;45953 B155\
      52.47;46037 B15552.48;45834 B15552.29;46076 B15552.30;46137 B15552.31;46196 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13376 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-410759) 33554432, degreeTerms% "13376 1;13382 -\
    1;22481 -1;23911 -1;25579 -1;33081 -1;28899 -1;33822 -1;35440 -1;39790 -1;28908 -1;33827 -1;35\
    448 -1;39797 -1;38714 -1;40545 -1;44144 -1;44571 -1;32520 -1;44886 -1;35570 -1;45049 -1;41107 \
    -1;45285 -1;41802 -1;45605 -1;41116 -1;45293 -1;41820 -1;45620 -1;45720 -1;46038 -1;46082 -1;4\
    6197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13382 B15552.0;22481 B15552.61;23911 B15552.62;25579 B15552.2;33081 B15552.4;28899 B15552\
      .34;33822 B15552.36;35440 B15552.6;39790 B15552.8;28908 B15552.50;33827 B15552.52;35448 \
      B15552.10;39797 B15552.12;38714 B15552.38;40545 B15552.40;44144 B15552.14;44571 B15552.1\
      6;32520 B15552.58;44886 B15552.60;35570 B15552.18;45049 B15552.20;41107 B15552.42;45285 \
      B15552.44;41802 B15552.22;45605 B15552.24;41116 B15552.65;45293 B15552.66;41820 B15552.2\
      6;45620 B15552.67;45720 B15552.46;46038 B15552.48;46082 B15552.30;46197 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13376 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-257797) 8388608, degreeTerms% "13376 1;1338\
    1 -1;23326 -1;23911 -1;31726 -1;33081 -1;31838 -1;33822 -1;39112 -1;39790 -1;31843 -1;3382\
    7 -1;39119 -1;39797 -1;39996 -1;40545 -1;44467 -1;44571 -1;43919 -1;44886 -1;44941 -1;4504\
    9 -1;45228 -1;45285 -1;45521 -1;45605 -1;45243 -1;45293 -1;45542 -1;45620 -1;45954 -1;4603\
    8 -1;46138 -1;46197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13381 B15552.0;23326 B15552.68;23911 B15552.62;31726 B15552.72;33081 B15552.4;31838 B15552.35;\
    33822 B15552.36;39112 B15552.7;39790 B15552.8;31843 B15552.51;33827 B15552.52;39119 B15552.11;\
    39797 B15552.12;39996 B15552.39;40545 B15552.40;44467 B15552.15;44571 B15552.16;43919 B15552.5\
    9;44886 B15552.60;44941 B15552.73;45049 B15552.20;45228 B15552.43;45285 B15552.44;45521 B15552\
    .23;45605 B15552.24;45243 B15552.55;45293 B15552.66;45542 B15552.27;45620 B15552.67;45954 B155\
    52.47;46038 B15552.48;46138 B15552.31;46197 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13376 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1540943) 67108864, degreeTerms% "13376 1;1\
    3380 -1;24389 -1;25579 -1;31726 -1;33081 -1;32780 -1;35440 -1;39112 -1;39790 -1;32810 -1;3\
    5448 -1;39119 -1;39797 -1;44023 -1;44144 -1;44467 -1;44571 -1;32978 -1;35570 -1;44941 -1;4\
    5049 -1;41286 -1;41802 -1;45521 -1;45605 -1;41316 -1;41820 -1;45542 -1;45620 -1;45844 -1;4\
    6082 -1;46138 -1;46197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13380 B15552.0;24389 B15552.1;25579 B15552.2;31726 B15552.72;33081 B15552.4;32780 B15552.5;354\
    40 B15552.6;39112 B15552.7;39790 B15552.8;32810 B15552.9;35448 B15552.10;39119 B15552.11;3979\
    7 B15552.12;44023 B15552.13;44144 B15552.14;44467 B15552.15;44571 B15552.16;32978 B15552.17;35\
    570 B15552.18;44941 B15552.73;45049 B15552.20;41286 B15552.21;41802 B15552.22;45521 B15552.23;\
    45605 B15552.24;41316 B15552.25;41820 B15552.26;45542 B15552.27;45620 B15552.67;45844 B15552.2\
    9;46082 B15552.30;46138 B15552.31;46197 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13376 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-558211) 33554432, degreeTerms% "13376 1;13\
    379 -1;26785 -1;28899 -1;31838 -1;33822 -1;32780 -1;35440 -1;39112 -1;39790 -1;38225 -1;38\
    714 -1;39996 -1;40545 -1;44023 -1;44144 -1;44467 -1;44571 -1;38967 -1;41107 -1;45228 -1;45\
    285 -1;41286 -1;41802 -1;45521 -1;45605 -1;45669 -1;45720 -1;45954 -1;46038 -1;45844 -1;46\
    082 -1;46138 -1;46197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13379 B15552.0;26785 B15552.33;28899 B15552.34;31838 B15552.35;33822 B15552.36;32780 B155\
      52.5;35440 B15552.6;39112 B15552.7;39790 B15552.8;38225 B15552.37;38714 B15552.38;39996 \
      B15552.39;40545 B15552.40;44023 B15552.13;44144 B15552.14;44467 B15552.15;44571 B15552.1\
      6;38967 B15552.41;41107 B15552.42;45228 B15552.43;45285 B15552.44;41286 B15552.21;41802 \
      B15552.22;45521 B15552.23;45605 B15552.24;45669 B15552.45;45720 B15552.46;45954 B15552.4\
      7;46038 B15552.48;45844 B15552.29;46082 B15552.30;46138 B15552.31;46197 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13376 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2004471) 67108864, degreeTerms% "13376 1;1\
    3378 -1;26802 -1;28908 -1;31843 -1;33827 -1;32810 -1;35448 -1;39119 -1;39797 -1;38225 -1;3\
    8714 -1;39996 -1;40545 -1;44023 -1;44144 -1;44467 -1;44571 -1;38986 -1;41116 -1;45243 -1;4\
    5293 -1;41316 -1;41820 -1;45542 -1;45620 -1;45669 -1;45720 -1;45954 -1;46038 -1;45844 -1;4\
    6082 -1;46138 -1;46197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13378 B15552.0;26802 B15552.49;28908 B15552.50;31843 B15552.51;33827 B15552.52;32810 B15552.9;\
    35448 B15552.10;39119 B15552.11;39797 B15552.12;38225 B15552.37;38714 B15552.38;39996 B15552.3\
    9;40545 B15552.40;44023 B15552.13;44144 B15552.14;44467 B15552.15;44571 B15552.16;38986 B15552\
    .53;41116 B15552.65;45243 B15552.55;45293 B15552.66;41316 B15552.25;41820 B15552.26;45542 B155\
    52.27;45620 B15552.67;45669 B15552.45;45720 B15552.46;45954 B15552.47;46038 B15552.48;45844 B1\
    5552.29;46082 B15552.30;46138 B15552.31;46197 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13376 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-486869) 33554432, degreeTerms% "13376 1;13\
    377 -1;30935 -1;32520 -1;43919 -1;44886 -1;32978 -1;35570 -1;44941 -1;45049 -1;38967 -1;41\
    107 -1;45228 -1;45285 -1;41286 -1;41802 -1;45521 -1;45605 -1;38986 -1;41116 -1;45243 -1;45\
    293 -1;41316 -1;41820 -1;45542 -1;45620 -1;45669 -1;45720 -1;45954 -1;46038 -1;45844 -1;46\
    082 -1;46138 -1;46197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13377 B15552.0;30935 B15552.57;32520 B15552.58;43919 B15552.59;44886 B15552.60;32978 B155\
      52.17;35570 B15552.18;44941 B15552.73;45049 B15552.20;38967 B15552.41;41107 B15552.42;45\
      228 B15552.43;45285 B15552.44;41286 B15552.21;41802 B15552.22;45521 B15552.23;45605 B155\
      52.24;38986 B15552.53;41116 B15552.65;45243 B15552.55;45293 B15552.66;41316 B15552.25;41\
      820 B15552.26;45542 B15552.27;45620 B15552.67;45669 B15552.45;45720 B15552.46;45954 B155\
      52.47;46038 B15552.48;45844 B15552.29;46082 B15552.30;46138 B15552.31;46197 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13383 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1344865) 67108864, degreeTerms% "13383 1;1\
    3388 -1;22482 -1;23912 -1;25585 -1;33084 -1;28904 -2;33825 -2;35451 -2;39800 -2;38713 -1;4\
    0544 -1;44146 -1;44572 -1;32523 -1;44891 -1;35579 -1;45058 -1;41115 -2;45292 -2;41827 -2;4\
    5623 -2;45727 -1;46039 -1;46089 -1;46198 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13388 B15552.0;22482 B15552.61;23912 B15552.62;25585 B15552.2;33084 B15552.4;28904 B15552\
      .34;33825 B15552.36;35451 B15552.6;39800 B15552.8;28904 B15552.50;33825 B15552.52;35451 \
      B15552.10;39800 B15552.12;38713 B15552.38;40544 B15552.40;44146 B15552.14;44572 B15552.1\
      6;32523 B15552.58;44891 B15552.60;35579 B15552.18;45058 B15552.20;41115 B15552.42;45292 \
      B15552.44;41827 B15552.22;45623 B15552.24;41115 B15552.54;45292 B15552.66;41827 B15552.2\
      6;45623 B15552.67;45727 B15552.46;46039 B15552.48;46089 B15552.30;46198 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13383 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-750485) 33554432, degreeTerms% "13383 1;13387 \
    -1;23327 -1;23912 -1;31730 -1;33084 -1;31841 -2;33825 -2;39122 -2;39800 -2;39995 -1;40544 -1;4\
    4471 -1;44572 -1;43920 -1;44891 -1;44959 -1;45058 -1;45241 -2;45292 -2;45551 -2;45623 -2;4595\
    5 -1;46039 -1;46139 -1;46198 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13387 B15552.0;23327 B15552.68;23912 B15552.62;31730 B15552.3;33084 B15552.4;31841 B15552\
      .35;33825 B15552.36;39122 B15552.7;39800 B15552.8;31841 B15552.51;33825 B15552.52;39122 \
      B15552.11;39800 B15552.12;39995 B15552.39;40544 B15552.40;44471 B15552.15;44572 B15552.1\
      6;43920 B15552.59;44891 B15552.60;44959 B15552.19;45058 B15552.20;45241 B15552.43;45292 \
      B15552.44;45551 B15552.23;45623 B15552.24;45241 B15552.55;45292 B15552.66;45551 B15552.2\
      7;45623 B15552.67;45955 B15552.47;46039 B15552.48;46139 B15552.31;46198 B15552.32"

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

end EN.Certificate.ReplayDegreeRows.Rows15632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15648


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13383 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1059103) 67108864, degreeTerms% "13383 1;13386 \
    -1;24411 -1;25585 -1;31730 -1;33084 -1;32831 -2;35451 -2;39122 -2;39800 -2;44029 -1;44146 -1;4\
    4471 -1;44572 -1;33015 -1;35579 -1;44959 -1;45058 -1;41349 -2;41827 -2;45551 -2;45623 -2;4588\
    3 -1;46089 -1;46139 -1;46198 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13386 B15552.0;24411 B15552.1;25585 B15552.2;31730 B15552.3;33084 B15552.4;32831 B15552.5;3545\
    1 B15552.6;39122 B15552.7;39800 B15552.8;32831 B15552.9;35451 B15552.10;39122 B15552.11;39800 \
    B15552.12;44029 B15552.13;44146 B15552.14;44471 B15552.15;44572 B15552.16;33015 B15552.17;3557\
    9 B15552.18;44959 B15552.19;45058 B15552.20;41349 B15552.21;41827 B15552.22;45551 B15552.23;45\
    623 B15552.24;41349 B15552.25;41827 B15552.26;45551 B15552.27;45623 B15552.67;45883 B15552.29;\
    46089 B15552.30;46139 B15552.31;46198 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13383 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-29051) 2097152, degreeTerms% "13383 1;1338\
    5 -1;26794 -1;28904 -1;31841 -1;33825 -1;32831 -1;35451 -1;39122 -1;39800 -1;38224 -1;3871\
    3 -1;39995 -1;40544 -1;44029 -1;44146 -1;44471 -1;44572 -1;38977 -1;41115 -1;45241 -1;4529\
    2 -1;41349 -1;41827 -1;45551 -1;45623 -1;45685 -1;45727 -1;45955 -1;46039 -1;45883 -1;4608\
    9 -1;46139 -1;46198 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13385 B15552.69;26794 B15552.33;28904 B15552.34;31841 B15552.35;33825 B15552.36;32831 B15\
      552.5;35451 B15552.6;39122 B15552.7;39800 B15552.8;38224 B15552.37;38713 B15552.38;3999\
      5 B15552.39;40544 B15552.40;44029 B15552.13;44146 B15552.14;44471 B15552.15;44572 B15552\
      .16;38977 B15552.41;41115 B15552.42;45241 B15552.43;45292 B15552.44;41349 B15552.21;4182\
      7 B15552.22;45551 B15552.23;45623 B15552.24;45685 B15552.45;45727 B15552.46;45955 B15552\
      .47;46039 B15552.48;45883 B15552.29;46089 B15552.30;46139 B15552.31;46198 B15552.32"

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
noncomputable def row2 : WeightedRow := ⟨mkRat (-29051) 2097152, degreeTerms% "13383 1;1338\
    5 -1;26794 -1;28904 -1;31841 -1;33825 -1;32831 -1;35451 -1;39122 -1;39800 -1;38224 -1;3871\
    3 -1;39995 -1;40544 -1;44029 -1;44146 -1;44471 -1;44572 -1;38977 -1;41115 -1;45241 -1;4529\
    2 -1;41349 -1;41827 -1;45551 -1;45623 -1;45685 -1;45727 -1;45955 -1;46039 -1;45883 -1;4608\
    9 -1;46139 -1;46198 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13383 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-548677) 33554432, degreeTerms% "13383 1;13384 -\
    1;30938 -1;32523 -1;43920 -1;44891 -1;33015 -1;35579 -1;44959 -1;45058 -1;38977 -2;41115 -2;45\
    241 -2;45292 -2;41349 -2;41827 -2;45551 -2;45623 -2;45685 -1;45727 -1;45955 -1;46039 -1;45883 \
    -1;46089 -1;46139 -1;46198 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13384 B15552.0;30938 B15552.57;32523 B15552.58;43920 B15552.59;44891 B15552.60;33015 B155\
      52.17;35579 B15552.18;44959 B15552.19;45058 B15552.20;38977 B15552.41;41115 B15552.42;45\
      241 B15552.43;45292 B15552.44;41349 B15552.21;41827 B15552.22;45551 B15552.23;45623 B155\
      52.24;38977 B15552.53;41115 B15552.54;45241 B15552.55;45292 B15552.66;41349 B15552.25;41\
      827 B15552.26;45551 B15552.27;45623 B15552.67;45685 B15552.45;45727 B15552.46;45955 B155\
      52.47;46039 B15552.48;45883 B15552.29;46089 B15552.30;46139 B15552.31;46198 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13389 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-457945) 67108864, degreeTerms% "13389 1;13393 -\
    1;22843 -1;23932 -1;29046 -2;33877 -2;33922 -1;39801 -1;31541 -1;34422 -1;39345 -2;40584 -2;44\
    229 -1;44573 -1;38202 -1;44169 -1;39426 -2;44281 -2;40619 -1;44592 -1;45625 -1;45728 -1;46225 \
    -2;46298 -2;46326 -1;46351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13393 B15552.76;22843 B15552.77;23932 B15552.78;29046 B15552.79;33877 B15552.80;29046 B15552.8\
    1;33877 B15552.82;33922 B15552.83;39801 B15552.84;31541 B15552.85;34422 B15552.86;39345 B15552\
    .87;40584 B15552.88;39345 B15552.89;40584 B15552.90;44229 B15552.91;44573 B15552.92;38202 B155\
    52.93;44169 B15552.94;39426 B15552.95;44281 B15552.96;39426 B15552.97;44281 B15552.98;40619 B1\
    5552.99;44592 B15552.100;45625 B15552.101;45728 B15552.102;46225 B15552.103;46298 B15552.104;4\
    6225 B15552.105;46298 B15552.106;46326 B15552.107;46351 B15552.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-457945) 67108864, degreeTerms% "13389 1;13393 -\
    1;22843 -1;23932 -1;29046 -2;33877 -2;33922 -1;39801 -1;31541 -1;34422 -1;39345 -2;40584 -2;44\
    229 -1;44573 -1;38202 -1;44169 -1;39426 -2;44281 -2;40619 -1;44592 -1;45625 -1;45728 -1;46225 \
    -2;46298 -2;46326 -1;46351 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13389 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-91257) 33554432, degreeTerms% "13389 1;1339\
    2 -1;22881 -1;29046 -2;33877 -1;23952 -1;33922 -2;39801 -1;38224 -1;39345 -2;40584 -1;4414\
    8 -1;44229 -2;44573 -1;31591 -1;39426 -2;44281 -1;34459 -1;40619 -2;44592 -1;45685 -1;4622\
    5 -2;46298 -1;45773 -1;46326 -2;46351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13392 B15552.109;22881 B15552.110;29046 B15552.79;29046 B15552.111;33877 B15552.80;23952 B1555\
    2.112;33922 B15552.83;33922 B15552.113;39801 B15552.84;38224 B15552.114;39345 B15552.87;39345 \
    B15552.115;40584 B15552.88;44148 B15552.116;44229 B15552.91;44229 B15552.117;44573 B15552.92;3\
    1591 B15552.118;39426 B15552.95;39426 B15552.119;44281 B15552.96;34459 B15552.120;40619 B15552\
    .99;40619 B15552.121;44592 B15552.100;45685 B15552.122;46225 B15552.103;46225 B15552.123;4629\
    8 B15552.104;45773 B15552.124;46326 B15552.107;46326 B15552.125;46351 B15552.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-91257) 33554432, degreeTerms% "13389 1;1339\
    2 -1;22881 -1;29046 -2;33877 -1;23952 -1;33922 -2;39801 -1;38224 -1;39345 -2;40584 -1;4414\
    8 -1;44229 -2;44573 -1;31591 -1;39426 -2;44281 -1;34459 -1;40619 -2;44592 -1;45685 -1;4622\
    5 -2;46298 -1;45773 -1;46326 -2;46351 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13389 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-621675) 67108864, degreeTerms% "13389 1;13391 -\
    1;30761 -1;31541 -2;34422 -1;38224 -2;39345 -4;40584 -2;44148 -1;44229 -2;44573 -1;44308 -1;45\
    625 -2;45728 -1;45685 -2;46225 -4;46298 -2;45773 -1;46326 -2;46351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13391 B15552.126;30761 B15552.127;31541 B15552.85;31541 B15552.128;34422 B15552.86;38224 B1555\
    2.114;39345 B15552.87;39345 B15552.115;40584 B15552.88;38224 B15552.129;39345 B15552.89;39345 \
    B15552.130;40584 B15552.90;44148 B15552.116;44229 B15552.91;44229 B15552.117;44573 B15552.92;4\
    4308 B15552.131;45625 B15552.101;45625 B15552.132;45728 B15552.102;45685 B15552.122;46225 B155\
    52.103;46225 B15552.123;46298 B15552.104;45685 B15552.133;46225 B15552.105;46225 B15552.134;46\
    298 B15552.106;45773 B15552.124;46326 B15552.107;46326 B15552.125;46351 B15552.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13389 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-6637) 33554432, degreeTerms% "13389 1;13390 -1;\
    30775 -1;38202 -2;44169 -1;31591 -2;39426 -4;44281 -2;34459 -1;40619 -2;44592 -1;44308 -1;4562\
    5 -2;45728 -1;45685 -2;46225 -4;46298 -2;45773 -1;46326 -2;46351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13390 B15552.126;30775 B15552.135;38202 B15552.93;38202 B15552.136;44169 B15552.94;31591 B1555\
    2.118;39426 B15552.95;39426 B15552.119;44281 B15552.96;31591 B15552.137;39426 B15552.97;39426 \
    B15552.138;44281 B15552.98;34459 B15552.120;40619 B15552.99;40619 B15552.121;44592 B15552.100;\
    44308 B15552.131;45625 B15552.101;45625 B15552.132;45728 B15552.102;45685 B15552.122;46225 B15\
    552.103;46225 B15552.123;46298 B15552.104;45685 B15552.133;46225 B15552.105;46225 B15552.134;4\
    6298 B15552.106;45773 B15552.124;46326 B15552.107;46326 B15552.125;46351 B15552.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13394 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1325759) 67108864, degreeTerms% "13394 1;1\
    3400 -1;22844 -1;23933 -1;29040 -1;33878 -1;29047 -1;33879 -1;33894 -1;39802 -1;31542 -1;3\
    4423 -1;39346 -1;40585 -1;39347 -1;40586 -1;44230 -1;44574 -1;38193 -1;44160 -1;39366 -1;4\
    4246 -1;39404 -1;44270 -1;40598 -1;44584 -1;45627 -1;45730 -1;46226 -1;46299 -1;46227 -1;4\
    6300 -1;46311 -1;46352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13400 B15552.126;22844 B15552.77;23933 B15552.78;29040 B15552.79;33878 B15552.80;29047 B15552.\
    81;33879 B15552.82;33894 B15552.83;39802 B15552.84;31542 B15552.85;34423 B15552.86;39346 B1555\
    2.87;40585 B15552.88;39347 B15552.89;40586 B15552.90;44230 B15552.91;44574 B15552.92;38193 B15\
    552.93;44160 B15552.94;39366 B15552.95;44246 B15552.96;39404 B15552.97;44270 B15552.98;40598 B\
    15552.99;44584 B15552.100;45627 B15552.101;45730 B15552.102;46226 B15552.103;46299 B15552.104;\
    46227 B15552.105;46300 B15552.106;46311 B15552.107;46352 B15552.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13394 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-725213) 33554432, degreeTerms% "13394 1;13\
    399 -1;22847 -1;23933 -1;29050 -1;33878 -1;29054 -1;33879 -1;33904 -1;39802 -1;31545 -1;34\
    423 -1;39350 -1;40585 -1;39351 -1;40586 -1;44233 -1;44574 -1;38207 -1;44160 -1;39377 -1;44\
    246 -1;39411 -1;44270 -1;40607 -1;44584 -1;45629 -1;45730 -1;46229 -1;46299 -1;46230 -1;46\
    300 -1;46318 -1;46352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13399 B15552.126;22847 B15552.139;23933 B15552.78;29050 B15552.111;33878 B15552.80;29054 B1555\
    2.140;33879 B15552.82;33904 B15552.113;39802 B15552.84;31545 B15552.128;34423 B15552.86;39350 \
    B15552.115;40585 B15552.88;39351 B15552.130;40586 B15552.90;44233 B15552.117;44574 B15552.92;3\
    8207 B15552.136;44160 B15552.94;39377 B15552.119;44246 B15552.96;39411 B15552.138;44270 B15552\
    .98;40607 B15552.121;44584 B15552.100;45629 B15552.132;45730 B15552.102;46229 B15552.123;4629\
    9 B15552.104;46230 B15552.134;46300 B15552.106;46318 B15552.125;46352 B15552.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13394 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-303549) 16777216, degreeTerms% "13394 1;13\
    398 -1;22858 -1;29040 -1;29050 -1;33878 -1;23943 -1;33894 -1;33904 -1;39802 -1;38197 -1;39\
    346 -1;39350 -1;40585 -1;44149 -1;44230 -1;44233 -1;44574 -1;31560 -1;39366 -1;39377 -1;44\
    246 -1;34440 -1;40598 -1;40607 -1;44584 -1;45654 -1;46226 -1;46229 -1;46299 -1;45756 -1;46\
    311 -1;46318 -1;46352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13398 B15552.126;22858 B15552.110;29040 B15552.79;29050 B15552.111;33878 B15552.80;23943 B1555\
    2.112;33894 B15552.83;33904 B15552.113;39802 B15552.84;38197 B15552.114;39346 B15552.87;39350 \
    B15552.115;40585 B15552.88;44149 B15552.116;44230 B15552.91;44233 B15552.117;44574 B15552.92;3\
    1560 B15552.118;39366 B15552.95;39377 B15552.119;44246 B15552.96;34440 B15552.120;40598 B15552\
    .99;40607 B15552.121;44584 B15552.100;45654 B15552.122;46226 B15552.103;46229 B15552.123;4629\
    9 B15552.104;45756 B15552.124;46311 B15552.107;46318 B15552.125;46352 B15552.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13394 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-659309) 33554432, degreeTerms% "13394 1;13\
    397 -1;22875 -1;29047 -1;29054 -1;33879 -1;23943 -1;33894 -1;33904 -1;39802 -1;38225 -1;39\
    347 -1;39351 -1;40586 -1;44149 -1;44230 -1;44233 -1;44574 -1;31580 -1;39404 -1;39411 -1;44\
    270 -1;34440 -1;40598 -1;40607 -1;44584 -1;45669 -1;46227 -1;46230 -1;46300 -1;45756 -1;46\
    311 -1;46318 -1;46352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13397 B15552.126;22875 B15552.141;29047 B15552.81;29054 B15552.140;33879 B15552.82;23943 B1555\
    2.112;33894 B15552.83;33904 B15552.113;39802 B15552.84;38225 B15552.129;39347 B15552.89;39351 \
    B15552.130;40586 B15552.90;44149 B15552.116;44230 B15552.91;44233 B15552.117;44574 B15552.92;3\
    1580 B15552.137;39404 B15552.97;39411 B15552.138;44270 B15552.98;34440 B15552.120;40598 B15552\
    .99;40607 B15552.121;44584 B15552.100;45669 B15552.133;46227 B15552.105;46230 B15552.134;4630\
    0 B15552.106;45756 B15552.124;46311 B15552.107;46318 B15552.125;46352 B15552.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13394 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-851223) 67108864, degreeTerms% "13394 1;13\
    396 -1;30762 -1;31542 -1;31545 -1;34423 -1;38197 -1;39346 -1;39350 -1;40585 -1;38225 -1;39\
    347 -1;39351 -1;40586 -1;44149 -1;44230 -1;44233 -1;44574 -1;44309 -1;45627 -1;45629 -1;45\
    730 -1;45654 -1;46226 -1;46229 -1;46299 -1;45669 -1;46227 -1;46230 -1;46300 -1;45756 -1;46\
    311 -1;46318 -1;46352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13396 B15552.126;30762 B15552.127;31542 B15552.85;31545 B15552.128;34423 B15552.86;38197 B1555\
    2.114;39346 B15552.87;39350 B15552.115;40585 B15552.88;38225 B15552.129;39347 B15552.89;39351 \
    B15552.130;40586 B15552.90;44149 B15552.116;44230 B15552.91;44233 B15552.117;44574 B15552.92;4\
    4309 B15552.131;45627 B15552.101;45629 B15552.132;45730 B15552.102;45654 B15552.122;46226 B155\
    52.103;46229 B15552.123;46299 B15552.104;45669 B15552.133;46227 B15552.105;46230 B15552.134;46\
    300 B15552.106;45756 B15552.124;46311 B15552.107;46318 B15552.125;46352 B15552.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13394 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-189033) 8388608, degreeTerms% "13394 1;13395 -\
    1;30771 -1;38193 -1;38207 -1;44160 -1;31560 -1;39366 -1;39377 -1;44246 -1;31580 -1;39404 -1;39\
    411 -1;44270 -1;34440 -1;40598 -1;40607 -1;44584 -1;44309 -1;45627 -1;45629 -1;45730 -1;45654 \
    -1;46226 -1;46229 -1;46299 -1;45669 -1;46227 -1;46230 -1;46300 -1;45756 -1;46311 -1;46318 -1;4\
    6352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13395 B15552.126;30771 B15552.135;38193 B15552.93;38207 B15552.136;44160 B15552.94;31560 B1555\
    2.118;39366 B15552.95;39377 B15552.119;44246 B15552.96;31580 B15552.137;39404 B15552.97;39411 \
    B15552.138;44270 B15552.98;34440 B15552.120;40598 B15552.99;40607 B15552.121;44584 B15552.100;\
    44309 B15552.131;45627 B15552.101;45629 B15552.132;45730 B15552.102;45654 B15552.122;46226 B15\
    552.103;46229 B15552.123;46299 B15552.104;45669 B15552.133;46227 B15552.105;46230 B15552.134;4\
    6300 B15552.106;45756 B15552.124;46311 B15552.107;46318 B15552.125;46352 B15552.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15648
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15664


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13401 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-105317) 33554432, degreeTerms% "13401 1;13406 -\
    1;22845 -1;23934 -1;29048 -2;33881 -2;33923 -1;39804 -1;31544 -1;34425 -1;39349 -2;40587 -2;44\
    232 -1;44575 -1;38184 -1;44170 -1;39422 -2;44283 -2;40617 -1;44594 -1;45628 -1;45731 -1;46228 \
    -2;46301 -2;46327 -1;46353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13406 B15552.126;22845 B15552.77;23934 B15552.78;29048 B15552.79;33881 B15552.80;29048 B15552.\
    81;33881 B15552.82;33923 B15552.83;39804 B15552.84;31544 B15552.85;34425 B15552.86;39349 B1555\
    2.87;40587 B15552.88;39349 B15552.89;40587 B15552.90;44232 B15552.91;44575 B15552.92;38184 B15\
    552.93;44170 B15552.94;39422 B15552.95;44283 B15552.96;39422 B15552.97;44283 B15552.98;40617 B\
    15552.99;44594 B15552.100;45628 B15552.101;45731 B15552.102;46228 B15552.103;46301 B15552.104;\
    46228 B15552.105;46301 B15552.106;46327 B15552.107;46353 B15552.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13401 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-448535) 67108864, degreeTerms% "13401 1;13405 -\
    1;22848 -1;23934 -1;29055 -2;33881 -2;33925 -1;39804 -1;31546 -1;34425 -1;39352 -2;40587 -2;44\
    234 -1;44575 -1;38204 -1;44170 -1;39428 -2;44283 -2;40621 -1;44594 -1;45630 -1;45731 -1;46231 \
    -2;46301 -2;46328 -1;46353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13405 B15552.126;22848 B15552.139;23934 B15552.78;29055 B15552.111;33881 B15552.80;29055 B1555\
    2.140;33881 B15552.82;33925 B15552.113;39804 B15552.84;31546 B15552.128;34425 B15552.86;39352 \
    B15552.115;40587 B15552.88;39352 B15552.130;40587 B15552.90;44234 B15552.117;44575 B15552.92;3\
    8204 B15552.136;44170 B15552.94;39428 B15552.119;44283 B15552.96;39428 B15552.138;44283 B15552\
    .98;40621 B15552.121;44594 B15552.100;45630 B15552.132;45731 B15552.102;46231 B15552.123;4630\
    1 B15552.104;46231 B15552.134;46301 B15552.106;46328 B15552.125;46353 B15552.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13401 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-567747) 67108864, degreeTerms% "13401 1;13404 -\
    1;22882 -1;29048 -1;29055 -1;33881 -1;23953 -1;33923 -1;33925 -1;39804 -1;38226 -1;39349 -1;39\
    352 -1;40587 -1;44150 -1;44232 -1;44234 -1;44575 -1;31588 -1;39422 -1;39428 -1;44283 -1;34456 \
    -1;40617 -1;40621 -1;44594 -1;45684 -1;46228 -1;46231 -1;46301 -1;45772 -1;46327 -1;46328 -1;4\
    6353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13404 B15552.142;22882 B15552.110;29048 B15552.79;29055 B15552.111;33881 B15552.80;23953 B1555\
    2.112;33923 B15552.83;33925 B15552.113;39804 B15552.84;38226 B15552.114;39349 B15552.87;39352 \
    B15552.115;40587 B15552.88;44150 B15552.116;44232 B15552.91;44234 B15552.117;44575 B15552.92;3\
    1588 B15552.118;39422 B15552.95;39428 B15552.119;44283 B15552.96;34456 B15552.120;40617 B15552\
    .99;40621 B15552.121;44594 B15552.100;45684 B15552.122;46228 B15552.103;46231 B15552.123;4630\
    1 B15552.104;45772 B15552.124;46327 B15552.107;46328 B15552.125;46353 B15552.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-567747) 67108864, degreeTerms% "13401 1;13404 -\
    1;22882 -1;29048 -1;29055 -1;33881 -1;23953 -1;33923 -1;33925 -1;39804 -1;38226 -1;39349 -1;39\
    352 -1;40587 -1;44150 -1;44232 -1;44234 -1;44575 -1;31588 -1;39422 -1;39428 -1;44283 -1;34456 \
    -1;40617 -1;40621 -1;44594 -1;45684 -1;46228 -1;46231 -1;46301 -1;45772 -1;46327 -1;46328 -1;4\
    6353 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13401 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1091535) 67108864, degreeTerms% "13401 1;13403 \
    -1;30763 -1;31544 -1;31546 -1;34425 -1;38226 -2;39349 -2;39352 -2;40587 -2;44150 -1;44232 -1;4\
    4234 -1;44575 -1;44302 -1;45628 -1;45630 -1;45731 -1;45684 -2;46228 -2;46231 -2;46301 -2;4577\
    2 -1;46327 -1;46328 -1;46353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13403 B15552.126;30763 B15552.127;31544 B15552.85;31546 B15552.128;34425 B15552.86;38226 B1555\
    2.114;39349 B15552.87;39352 B15552.115;40587 B15552.88;38226 B15552.129;39349 B15552.89;39352 \
    B15552.130;40587 B15552.90;44150 B15552.116;44232 B15552.91;44234 B15552.117;44575 B15552.92;4\
    4302 B15552.143;45628 B15552.101;45630 B15552.132;45731 B15552.102;45684 B15552.122;46228 B155\
    52.103;46231 B15552.123;46301 B15552.104;45684 B15552.133;46228 B15552.105;46231 B15552.134;46\
    301 B15552.106;45772 B15552.124;46327 B15552.107;46328 B15552.125;46353 B15552.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13401 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-356397) 67108864, degreeTerms% "13401 1;13402 -\
    1;30755 -1;38184 -1;38204 -1;44170 -1;31588 -2;39422 -2;39428 -2;44283 -2;34456 -1;40617 -1;40\
    621 -1;44594 -1;44302 -1;45628 -1;45630 -1;45731 -1;45684 -2;46228 -2;46231 -2;46301 -2;45772 \
    -1;46327 -1;46328 -1;46353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13402 B15552.126;30755 B15552.135;38184 B15552.93;38204 B15552.136;44170 B15552.94;31588 B1555\
    2.118;39422 B15552.95;39428 B15552.119;44283 B15552.96;31588 B15552.137;39422 B15552.97;39428 \
    B15552.138;44283 B15552.98;34456 B15552.120;40617 B15552.99;40621 B15552.121;44594 B15552.100;\
    44302 B15552.143;45628 B15552.101;45630 B15552.132;45731 B15552.102;45684 B15552.122;46228 B15\
    552.103;46231 B15552.123;46301 B15552.104;45684 B15552.133;46228 B15552.105;46231 B15552.134;4\
    6301 B15552.106;45772 B15552.124;46327 B15552.107;46328 B15552.125;46353 B15552.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13407 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-163737) 33554432, degreeTerms% "13407 1;13409 -\
    1;22849 -1;23935 -1;29051 -2;33882 -3;39805 -1;31549 -1;34428 -1;39354 -4;40589 -3;44235 -3;44\
    576 -2;38206 -1;44151 -1;45634 -1;45735 -1;46232 -2;46302 -3;46354 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13409 B15552.144;22849 B15552.77;23935 B15552.78;29051 B15552.79;33882 B15552.80;29051 B15552.\
    81;33882 B15552.82;33882 B15552.83;39805 B15552.84;31549 B15552.85;34428 B15552.86;39354 B1555\
    2.87;40589 B15552.88;39354 B15552.89;40589 B15552.90;44235 B15552.91;44576 B15552.92;38206 B15\
    552.93;44151 B15552.94;39354 B15552.95;44235 B15552.96;39354 B15552.97;44235 B15552.98;40589 B\
    15552.99;44576 B15552.100;45634 B15552.101;45735 B15552.102;46232 B15552.103;46302 B15552.104;\
    46232 B15552.105;46302 B15552.106;46302 B15552.107;46354 B15552.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-163737) 33554432, degreeTerms% "13407 1;13409 -\
    1;22849 -1;23935 -1;29051 -2;33882 -3;39805 -1;31549 -1;34428 -1;39354 -4;40589 -3;44235 -3;44\
    576 -2;38206 -1;44151 -1;45634 -1;45735 -1;46232 -2;46302 -3;46354 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13407 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-163737) 33554432, degreeTerms% "13407 1;13409 -\
    1;22849 -1;29051 -2;33882 -3;23935 -1;39805 -1;38206 -1;39354 -4;40589 -3;44151 -1;44235 -3;44\
    576 -2;31549 -1;34428 -1;45634 -1;46232 -2;46302 -3;45735 -1;46354 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13409 B15552.144;22849 B15552.77;23935 B15552.78;29051 B15552.79;33882 B15552.80;29051 B15552.\
    81;33882 B15552.82;33882 B15552.83;39805 B15552.84;31549 B15552.85;34428 B15552.86;39354 B1555\
    2.87;40589 B15552.88;39354 B15552.89;40589 B15552.90;44235 B15552.91;44576 B15552.92;38206 B15\
    552.93;44151 B15552.94;39354 B15552.95;44235 B15552.96;39354 B15552.97;44235 B15552.98;40589 B\
    15552.99;44576 B15552.100;45634 B15552.101;45735 B15552.102;46232 B15552.103;46302 B15552.104;\
    46232 B15552.105;46302 B15552.106;46302 B15552.107;46354 B15552.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-163737) 33554432, degreeTerms% "13407 1;13409 -\
    1;22849 -1;29051 -2;33882 -3;23935 -1;39805 -1;38206 -1;39354 -4;40589 -3;44151 -1;44235 -3;44\
    576 -2;31549 -1;34428 -1;45634 -1;46232 -2;46302 -3;45735 -1;46354 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13407 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-58499) 33554432, degreeTerms% "13407 1;13408 -\
    1;30764 -1;31549 -2;34428 -1;38206 -2;39354 -4;40589 -2;44151 -1;44235 -2;44576 -1;44310 -1;45\
    634 -4;45735 -2;46232 -4;46302 -4;46354 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13408 B15552.145;30764 B15552.127;31549 B15552.85;31549 B15552.128;34428 B15552.86;38206 B1555\
    2.114;39354 B15552.87;39354 B15552.115;40589 B15552.88;38206 B15552.129;39354 B15552.89;39354 \
    B15552.130;40589 B15552.90;44151 B15552.116;44235 B15552.91;44235 B15552.117;44576 B15552.92;4\
    4310 B15552.131;45634 B15552.101;45634 B15552.132;45735 B15552.102;45634 B15552.122;46232 B155\
    52.103;46232 B15552.123;46302 B15552.104;45634 B15552.133;46232 B15552.105;46232 B15552.134;46\
    302 B15552.106;45735 B15552.124;46302 B15552.107;46302 B15552.125;46354 B15552.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13407 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-58499) 33554432, degreeTerms% "13407 1;13408 -\
    1;30764 -1;38206 -2;44151 -1;31549 -2;39354 -4;44235 -2;34428 -1;40589 -2;44576 -1;44310 -1;45\
    634 -4;45735 -2;46232 -4;46302 -4;46354 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13408 B15552.145;30764 B15552.127;31549 B15552.85;31549 B15552.128;34428 B15552.86;38206 B1555\
    2.114;39354 B15552.87;39354 B15552.115;40589 B15552.88;38206 B15552.129;39354 B15552.89;39354 \
    B15552.130;40589 B15552.90;44151 B15552.116;44235 B15552.91;44235 B15552.117;44576 B15552.92;4\
    4310 B15552.131;45634 B15552.101;45634 B15552.132;45735 B15552.102;45634 B15552.122;46232 B155\
    52.103;46232 B15552.123;46302 B15552.104;45634 B15552.133;46232 B15552.105;46232 B15552.134;46\
    302 B15552.106;45735 B15552.124;46302 B15552.107;46302 B15552.125;46354 B15552.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13410 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-643363) 67108864, degreeTerms% "13410 1;13\
    415 -1;22850 -1;23936 -1;29052 -1;33883 -1;29056 -1;33885 -1;33918 -1;39807 -1;31547 -1;34\
    426 -1;39353 -1;40588 -1;39356 -1;40590 -1;44237 -1;44577 -1;38208 -1;44166 -1;39396 -1;44\
    263 -1;39417 -1;44277 -1;40614 -1;44590 -1;45633 -1;45734 -1;46233 -1;46303 -1;46234 -1;46\
    304 -1;46323 -1;46355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13415 B15552.76;22850 B15552.77;23936 B15552.78;29052 B15552.79;33883 B15552.80;29056 B15552.8\
    1;33885 B15552.82;33918 B15552.83;39807 B15552.84;31547 B15552.85;34426 B15552.86;39353 B15552\
    .87;40588 B15552.88;39356 B15552.89;40590 B15552.90;44237 B15552.91;44577 B15552.92;38208 B155\
    52.93;44166 B15552.94;39396 B15552.95;44263 B15552.96;39417 B15552.97;44277 B15552.98;40614 B1\
    5552.99;44590 B15552.100;45633 B15552.101;45734 B15552.102;46233 B15552.103;46303 B15552.104;4\
    6234 B15552.105;46304 B15552.106;46323 B15552.107;46355 B15552.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-643363) 67108864, degreeTerms% "13410 1;13\
    415 -1;22850 -1;23936 -1;29052 -1;33883 -1;29056 -1;33885 -1;33918 -1;39807 -1;31547 -1;34\
    426 -1;39353 -1;40588 -1;39356 -1;40590 -1;44237 -1;44577 -1;38208 -1;44166 -1;39396 -1;44\
    263 -1;39417 -1;44277 -1;40614 -1;44590 -1;45633 -1;45734 -1;46233 -1;46303 -1;46234 -1;46\
    304 -1;46323 -1;46355 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13410 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-350211) 67108864, degreeTerms% "13410 1;13414 \
    -1;22865 -1;29052 -2;33883 -1;23950 -1;33918 -2;39807 -1;38188 -1;39353 -2;40588 -1;44152 -1;4\
    4237 -2;44577 -1;31573 -1;39396 -2;44263 -1;34452 -1;40614 -2;44590 -1;45661 -1;46233 -2;4630\
    3 -1;45762 -1;46323 -2;46355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13414 B15552.126;22865 B15552.110;29052 B15552.79;29052 B15552.111;33883 B15552.80;23950 B1555\
    2.112;33918 B15552.83;33918 B15552.113;39807 B15552.84;38188 B15552.114;39353 B15552.87;39353 \
    B15552.115;40588 B15552.88;44152 B15552.116;44237 B15552.91;44237 B15552.117;44577 B15552.92;3\
    1573 B15552.118;39396 B15552.95;39396 B15552.119;44263 B15552.96;34452 B15552.120;40614 B15552\
    .99;40614 B15552.121;44590 B15552.100;45661 B15552.122;46233 B15552.103;46233 B15552.123;4630\
    3 B15552.104;45762 B15552.124;46323 B15552.107;46323 B15552.125;46355 B15552.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13410 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-234653) 16777216, degreeTerms% "13410 1;13413 \
    -1;22879 -1;29056 -2;33885 -1;23950 -1;33918 -2;39807 -1;38217 -1;39356 -2;40590 -1;44152 -1;4\
    4237 -2;44577 -1;31584 -1;39417 -2;44277 -1;34452 -1;40614 -2;44590 -1;45674 -1;46234 -2;4630\
    4 -1;45762 -1;46323 -2;46355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13413 B15552.126;22879 B15552.141;29056 B15552.81;29056 B15552.140;33885 B15552.82;23950 B1555\
    2.112;33918 B15552.83;33918 B15552.113;39807 B15552.84;38217 B15552.129;39356 B15552.89;39356 \
    B15552.130;40590 B15552.90;44152 B15552.116;44237 B15552.91;44237 B15552.117;44577 B15552.92;3\
    1584 B15552.137;39417 B15552.97;39417 B15552.138;44277 B15552.98;34452 B15552.120;40614 B15552\
    .99;40614 B15552.121;44590 B15552.100;45674 B15552.133;46234 B15552.105;46234 B15552.134;4630\
    4 B15552.106;45762 B15552.124;46323 B15552.107;46323 B15552.125;46355 B15552.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15664
end
end

/- ENReplay.Batches.Degree.B0245 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15680


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13410 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-64835) 8388608, degreeTerms% "13410 1;1341\
    2 -1;30751 -1;31547 -2;34426 -1;38188 -1;39353 -2;40588 -1;38217 -1;39356 -2;40590 -1;4415\
    2 -1;44237 -2;44577 -1;44299 -1;45633 -2;45734 -1;45661 -1;46233 -2;46303 -1;45674 -1;4623\
    4 -2;46304 -1;45762 -1;46323 -2;46355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13412 B15552.126;30751 B15552.127;31547 B15552.85;31547 B15552.128;34426 B15552.86;38188 B1555\
    2.114;39353 B15552.87;39353 B15552.115;40588 B15552.88;38217 B15552.129;39356 B15552.89;39356 \
    B15552.130;40590 B15552.90;44152 B15552.116;44237 B15552.91;44237 B15552.117;44577 B15552.92;4\
    4299 B15552.131;45633 B15552.101;45633 B15552.132;45734 B15552.102;45661 B15552.122;46233 B155\
    52.103;46233 B15552.123;46303 B15552.104;45674 B15552.133;46234 B15552.105;46234 B15552.134;46\
    304 B15552.106;45762 B15552.124;46323 B15552.107;46323 B15552.125;46355 B15552.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13410 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-218551) 33554432, degreeTerms% "13410 1;13411 -\
    1;30774 -1;38208 -2;44166 -1;31573 -1;39396 -2;44263 -1;31584 -1;39417 -2;44277 -1;34452 -1;40\
    614 -2;44590 -1;44299 -1;45633 -2;45734 -1;45661 -1;46233 -2;46303 -1;45674 -1;46234 -2;46304 \
    -1;45762 -1;46323 -2;46355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13411 B15552.126;30774 B15552.135;38208 B15552.93;38208 B15552.136;44166 B15552.94;31573 B1555\
    2.118;39396 B15552.95;39396 B15552.119;44263 B15552.96;31584 B15552.137;39417 B15552.97;39417 \
    B15552.138;44277 B15552.98;34452 B15552.120;40614 B15552.99;40614 B15552.121;44590 B15552.100;\
    44299 B15552.131;45633 B15552.101;45633 B15552.132;45734 B15552.102;45661 B15552.122;46233 B15\
    552.103;46233 B15552.123;46303 B15552.104;45674 B15552.133;46234 B15552.105;46234 B15552.134;4\
    6304 B15552.106;45762 B15552.124;46323 B15552.107;46323 B15552.125;46355 B15552.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-37683) 4194304, degreeTerms% "13416 1;1341\
    9 -1;22851 -1;23937 -1;29039 -1;33886 -2;29057 -1;33898 -1;39808 -1;31550 -1;34429 -1;3935\
    8 -2;40591 -2;39370 -1;40600 -1;44239 -2;44578 -2;38191 -1;44154 -1;39400 -1;44267 -1;4564\
    4 -1;45746 -1;46235 -1;46305 -2;46240 -1;46314 -1;46356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13419 B15552.145;22851 B15552.77;23937 B15552.78;29039 B15552.79;33886 B15552.80;29057 B15552.\
    81;33898 B15552.82;33886 B15552.83;39808 B15552.84;31550 B15552.85;34429 B15552.86;39358 B1555\
    2.87;40591 B15552.88;39370 B15552.89;40600 B15552.90;44239 B15552.91;44578 B15552.92;38191 B15\
    552.93;44154 B15552.94;39358 B15552.95;44239 B15552.96;39400 B15552.97;44267 B15552.98;40591 B\
    15552.99;44578 B15552.100;45644 B15552.101;45746 B15552.102;46235 B15552.103;46305 B15552.104;\
    46240 B15552.105;46314 B15552.106;46305 B15552.107;46356 B15552.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-499671) 67108864, degreeTerms% "13416 1;13418 -\
    1;22872 -1;23937 -1;29057 -1;33886 -1;29078 -1;33898 -2;39808 -1;31574 -1;34429 -1;39400 -1;40\
    591 -1;39408 -2;40600 -2;44267 -2;44578 -2;38227 -1;44154 -1;39370 -1;44239 -1;45662 -1;45746 \
    -1;46240 -1;46305 -1;46252 -1;46314 -2;46356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13418 B15552.145;22872 B15552.139;23937 B15552.78;29057 B15552.146;33886 B15552.80;29078 B1555\
    2.140;33898 B15552.82;33898 B15552.113;39808 B15552.84;31574 B15552.128;34429 B15552.86;39400 \
    B15552.115;40591 B15552.88;39408 B15552.130;40600 B15552.90;44267 B15552.117;44578 B15552.92;3\
    8227 B15552.136;44154 B15552.94;39370 B15552.119;44239 B15552.96;39408 B15552.138;44267 B15552\
    .98;40600 B15552.121;44578 B15552.100;45662 B15552.132;45746 B15552.102;46240 B15552.147;4630\
    5 B15552.104;46252 B15552.134;46314 B15552.106;46314 B15552.125;46356 B15552.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-37683) 4194304, degreeTerms% "13416 1;1341\
    9 -1;22851 -1;29039 -1;29057 -1;33886 -2;23937 -1;33898 -1;39808 -1;38191 -1;39358 -2;3940\
    0 -1;40591 -2;44154 -1;44239 -2;44267 -1;44578 -2;31550 -1;39370 -1;34429 -1;40600 -1;4564\
    4 -1;46235 -1;46240 -1;46305 -2;45746 -1;46314 -1;46356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13419 B15552.145;22851 B15552.77;23937 B15552.78;29039 B15552.79;33886 B15552.80;29057 B15552.\
    81;33898 B15552.82;33886 B15552.83;39808 B15552.84;31550 B15552.85;34429 B15552.86;39358 B1555\
    2.87;40591 B15552.88;39370 B15552.89;40600 B15552.90;44239 B15552.91;44578 B15552.92;38191 B15\
    552.93;44154 B15552.94;39358 B15552.95;44239 B15552.96;39400 B15552.97;44267 B15552.98;40591 B\
    15552.99;44578 B15552.100;45644 B15552.101;45746 B15552.102;46235 B15552.103;46305 B15552.104;\
    46240 B15552.105;46314 B15552.106;46305 B15552.107;46356 B15552.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-499671) 67108864, degreeTerms% "13416 1;13418 -\
    1;22872 -1;29057 -1;29078 -1;33898 -2;23937 -1;33886 -1;39808 -1;38227 -1;39370 -1;39408 -2;40\
    600 -2;44154 -1;44239 -1;44267 -2;44578 -2;31574 -1;39400 -1;34429 -1;40591 -1;45662 -1;46240 \
    -1;46252 -1;46314 -2;45746 -1;46305 -1;46356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13418 B15552.145;22872 B15552.139;23937 B15552.78;29057 B15552.146;33886 B15552.80;29078 B1555\
    2.140;33898 B15552.82;33898 B15552.113;39808 B15552.84;31574 B15552.128;34429 B15552.86;39400 \
    B15552.115;40591 B15552.88;39408 B15552.130;40600 B15552.90;44267 B15552.117;44578 B15552.92;3\
    8227 B15552.136;44154 B15552.94;39370 B15552.119;44239 B15552.96;39408 B15552.138;44267 B15552\
    .98;40600 B15552.121;44578 B15552.100;45662 B15552.132;45746 B15552.102;46240 B15552.147;4630\
    5 B15552.104;46252 B15552.134;46314 B15552.106;46314 B15552.125;46356 B15552.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-661177) 67108864, degreeTerms% "13416 1;13417 -\
    1;30765 -1;31550 -1;31574 -1;34429 -1;38191 -1;39358 -1;39400 -1;40591 -1;38227 -1;39370 -1;39\
    408 -1;40600 -1;44154 -1;44239 -1;44267 -1;44578 -1;44311 -1;45644 -2;45662 -2;45746 -2;46235 \
    -1;46240 -2;46305 -2;46252 -1;46314 -2;46356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13417 B15552.145;30765 B15552.127;31550 B15552.85;31574 B15552.128;34429 B15552.86;38191 B1555\
    2.114;39358 B15552.87;39400 B15552.115;40591 B15552.88;38227 B15552.129;39370 B15552.89;39408 \
    B15552.130;40600 B15552.90;44154 B15552.116;44239 B15552.91;44267 B15552.117;44578 B15552.92;4\
    4311 B15552.131;45644 B15552.101;45662 B15552.132;45746 B15552.102;45644 B15552.122;46235 B155\
    52.103;46240 B15552.147;46305 B15552.104;45662 B15552.133;46240 B15552.105;46252 B15552.134;46\
    314 B15552.106;45746 B15552.124;46305 B15552.107;46314 B15552.125;46356 B15552.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-661177) 67108864, degreeTerms% "13416 1;13417 -\
    1;30765 -1;38191 -1;38227 -1;44154 -1;31550 -1;39358 -1;39370 -1;44239 -1;31574 -1;39400 -1;39\
    408 -1;44267 -1;34429 -1;40591 -1;40600 -1;44578 -1;44311 -1;45644 -2;45662 -2;45746 -2;46235 \
    -1;46240 -2;46305 -2;46252 -1;46314 -2;46356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13417 B15552.145;30765 B15552.127;31550 B15552.85;31574 B15552.128;34429 B15552.86;38191 B1555\
    2.114;39358 B15552.87;39400 B15552.115;40591 B15552.88;38227 B15552.129;39370 B15552.89;39408 \
    B15552.130;40600 B15552.90;44154 B15552.116;44239 B15552.91;44267 B15552.117;44578 B15552.92;4\
    4311 B15552.131;45644 B15552.101;45662 B15552.132;45746 B15552.102;45644 B15552.122;46235 B155\
    52.103;46240 B15552.147;46305 B15552.104;45662 B15552.133;46240 B15552.105;46252 B15552.134;46\
    314 B15552.106;45746 B15552.124;46305 B15552.107;46314 B15552.125;46356 B15552.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13420 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-442169) 33554432, degreeTerms% "13420 1;13425 -\
    1;22852 -1;23938 -1;29041 -2;33887 -2;33890 -1;39809 -1;31551 -1;34430 -1;39359 -2;40592 -2;44\
    240 -1;44579 -1;38192 -1;44157 -1;39362 -2;44243 -2;40594 -1;44581 -1;45645 -1;45747 -1;46236 \
    -2;46306 -2;46308 -1;46357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13425 B15552.126;22852 B15552.77;23938 B15552.78;29041 B15552.79;33887 B15552.80;29041 B15552.\
    81;33887 B15552.82;33890 B15552.83;39809 B15552.84;31551 B15552.85;34430 B15552.86;39359 B1555\
    2.87;40592 B15552.88;39359 B15552.89;40592 B15552.90;44240 B15552.91;44579 B15552.92;38192 B15\
    552.93;44157 B15552.94;39362 B15552.95;44243 B15552.96;39362 B15552.97;44243 B15552.98;40594 B\
    15552.99;44581 B15552.100;45645 B15552.101;45747 B15552.102;46236 B15552.103;46306 B15552.104;\
    46236 B15552.105;46306 B15552.106;46308 B15552.107;46357 B15552.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13420 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-465599) 67108864, degreeTerms% "13420 1;13424 -\
    1;22873 -1;23938 -1;29063 -2;33887 -2;33901 -1;39809 -1;31575 -1;34430 -1;39401 -2;40592 -2;44\
    268 -1;44579 -1;38229 -1;44157 -1;39374 -2;44243 -2;40603 -1;44581 -1;45663 -1;45747 -1;46243 \
    -2;46306 -2;46316 -1;46357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13424 B15552.126;22873 B15552.139;23938 B15552.78;29063 B15552.146;33887 B15552.80;29063 B1555\
    2.148;33887 B15552.82;33901 B15552.113;39809 B15552.84;31575 B15552.128;34430 B15552.86;39401 \
    B15552.115;40592 B15552.88;39401 B15552.130;40592 B15552.90;44268 B15552.117;44579 B15552.92;3\
    8229 B15552.136;44157 B15552.94;39374 B15552.119;44243 B15552.96;39374 B15552.138;44243 B15552\
    .98;40603 B15552.121;44581 B15552.100;45663 B15552.132;45747 B15552.102;46243 B15552.147;4630\
    6 B15552.104;46243 B15552.149;46306 B15552.106;46316 B15552.125;46357 B15552.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13420 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-253409) 33554432, degreeTerms% "13420 1;13\
    423 -1;22855 -1;29041 -1;29063 -1;33887 -1;23940 -1;33890 -1;33901 -1;39809 -1;38198 -1;39\
    359 -1;39401 -1;40592 -1;44155 -1;44240 -1;44268 -1;44579 -1;31554 -1;39362 -1;39374 -1;44\
    243 -1;34433 -1;40594 -1;40603 -1;44581 -1;45647 -1;46236 -1;46243 -1;46306 -1;45749 -1;46\
    308 -1;46316 -1;46357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13423 B15552.142;22855 B15552.110;29041 B15552.79;29063 B15552.146;33887 B15552.80;23940 B1555\
    2.112;33890 B15552.83;33901 B15552.113;39809 B15552.84;38198 B15552.114;39359 B15552.87;39401 \
    B15552.115;40592 B15552.88;44155 B15552.116;44240 B15552.91;44268 B15552.117;44579 B15552.92;3\
    1554 B15552.118;39362 B15552.95;39374 B15552.119;44243 B15552.96;34433 B15552.120;40594 B15552\
    .99;40603 B15552.121;44581 B15552.100;45647 B15552.122;46236 B15552.103;46243 B15552.147;4630\
    6 B15552.104;45749 B15552.124;46308 B15552.107;46316 B15552.125;46357 B15552.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-253409) 33554432, degreeTerms% "13420 1;13\
    423 -1;22855 -1;29041 -1;29063 -1;33887 -1;23940 -1;33890 -1;33901 -1;39809 -1;38198 -1;39\
    359 -1;39401 -1;40592 -1;44155 -1;44240 -1;44268 -1;44579 -1;31554 -1;39362 -1;39374 -1;44\
    243 -1;34433 -1;40594 -1;40603 -1;44581 -1;45647 -1;46236 -1;46243 -1;46306 -1;45749 -1;46\
    308 -1;46316 -1;46357 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13420 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-188091) 8388608, degreeTerms% "13420 1;13422 -\
    1;30766 -1;31551 -1;31575 -1;34430 -1;38198 -2;39359 -2;39401 -2;40592 -2;44155 -1;44240 -1;44\
    268 -1;44579 -1;44312 -1;45645 -1;45663 -1;45747 -1;45647 -2;46236 -2;46243 -2;46306 -2;45749 \
    -1;46308 -1;46316 -1;46357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13422 B15552.126;30766 B15552.127;31551 B15552.85;31575 B15552.128;34430 B15552.86;38198 B1555\
    2.114;39359 B15552.87;39401 B15552.115;40592 B15552.88;38198 B15552.129;39359 B15552.89;39401 \
    B15552.130;40592 B15552.90;44155 B15552.116;44240 B15552.91;44268 B15552.117;44579 B15552.92;4\
    4312 B15552.131;45645 B15552.101;45663 B15552.132;45747 B15552.102;45647 B15552.122;46236 B155\
    52.103;46243 B15552.147;46306 B15552.104;45647 B15552.133;46236 B15552.105;46243 B15552.149;46\
    306 B15552.106;45749 B15552.124;46308 B15552.107;46316 B15552.125;46357 B15552.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13420 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-713665) 67108864, degreeTerms% "13420 1;13421 \
    -1;30768 -1;38192 -1;38229 -1;44157 -1;31554 -2;39362 -2;39374 -2;44243 -2;34433 -1;40594 -1;4\
    0603 -1;44581 -1;44312 -1;45645 -1;45663 -1;45747 -1;45647 -2;46236 -2;46243 -2;46306 -2;4574\
    9 -1;46308 -1;46316 -1;46357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13421 B15552.126;30768 B15552.135;38192 B15552.93;38229 B15552.136;44157 B15552.94;31554 B1555\
    2.118;39362 B15552.95;39374 B15552.119;44243 B15552.96;31554 B15552.137;39362 B15552.97;39374 \
    B15552.138;44243 B15552.98;34433 B15552.120;40594 B15552.99;40603 B15552.121;44581 B15552.100;\
    44312 B15552.131;45645 B15552.101;45663 B15552.132;45747 B15552.102;45647 B15552.122;46236 B15\
    552.103;46243 B15552.147;46306 B15552.104;45647 B15552.133;46236 B15552.105;46243 B15552.149;4\
    6306 B15552.106;45749 B15552.124;46308 B15552.107;46316 B15552.125;46357 B15552.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-478767) 67108864, degreeTerms% "13426 1;13\
    432 -1;22853 -1;23939 -1;29042 -1;33889 -1;29058 -1;33900 -1;33895 -1;39811 -1;31553 -1;34\
    432 -1;39361 -1;40593 -1;39372 -1;40602 -1;44242 -1;44580 -1;38183 -1;44161 -1;39365 -1;44\
    248 -1;39403 -1;44272 -1;40597 -1;44585 -1;45646 -1;45748 -1;46237 -1;46307 -1;46241 -1;46\
    315 -1;46312 -1;46358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13432 B15552.126;22853 B15552.77;23939 B15552.78;29042 B15552.79;33889 B15552.80;29058 B15552.\
    81;33900 B15552.82;33895 B15552.83;39811 B15552.84;31553 B15552.85;34432 B15552.86;39361 B1555\
    2.87;40593 B15552.88;39372 B15552.89;40602 B15552.90;44242 B15552.91;44580 B15552.92;38183 B15\
    552.93;44161 B15552.94;39365 B15552.95;44248 B15552.96;39403 B15552.97;44272 B15552.98;40597 B\
    15552.99;44585 B15552.100;45646 B15552.101;45748 B15552.102;46237 B15552.103;46307 B15552.104;\
    46241 B15552.105;46315 B15552.106;46312 B15552.107;46358 B15552.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-578565) 67108864, degreeTerms% "13426 1;13\
    431 -1;22874 -1;23939 -1;29065 -1;33889 -1;29079 -1;33900 -1;33907 -1;39811 -1;31576 -1;34\
    432 -1;39402 -1;40593 -1;39409 -1;40602 -1;44269 -1;44580 -1;38218 -1;44161 -1;39379 -1;44\
    248 -1;39413 -1;44272 -1;40609 -1;44585 -1;45664 -1;45748 -1;46246 -1;46307 -1;46253 -1;46\
    315 -1;46320 -1;46358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13431 B15552.126;22874 B15552.139;23939 B15552.78;29065 B15552.146;33889 B15552.80;29079 B1555\
    2.140;33900 B15552.82;33907 B15552.113;39811 B15552.84;31576 B15552.128;34432 B15552.86;39402 \
    B15552.115;40593 B15552.88;39409 B15552.130;40602 B15552.90;44269 B15552.117;44580 B15552.92;3\
    8218 B15552.136;44161 B15552.94;39379 B15552.119;44248 B15552.96;39413 B15552.138;44272 B15552\
    .98;40609 B15552.121;44585 B15552.100;45664 B15552.132;45748 B15552.102;46246 B15552.147;4630\
    7 B15552.104;46253 B15552.134;46315 B15552.106;46320 B15552.125;46358 B15552.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15696


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-8375) 1048576, degreeTerms% "13426 1;13430 \
    -1;22859 -1;29042 -1;29065 -1;33889 -1;23944 -1;33895 -1;33907 -1;39811 -1;38199 -1;39361 \
    -1;39402 -1;40593 -1;44156 -1;44242 -1;44269 -1;44580 -1;31557 -1;39365 -1;39379 -1;44248 \
    -1;34437 -1;40597 -1;40609 -1;44585 -1;45652 -1;46237 -1;46246 -1;46307 -1;45754 -1;46312 \
    -1;46320 -1;46358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13430 B15552.126;22859 B15552.110;29042 B15552.79;29065 B15552.146;33889 B15552.80;23944 B1555\
    2.112;33895 B15552.83;33907 B15552.113;39811 B15552.84;38199 B15552.114;39361 B15552.87;39402 \
    B15552.115;40593 B15552.88;44156 B15552.116;44242 B15552.91;44269 B15552.117;44580 B15552.92;3\
    1557 B15552.118;39365 B15552.95;39379 B15552.119;44248 B15552.96;34437 B15552.120;40597 B15552\
    .99;40609 B15552.121;44585 B15552.100;45652 B15552.122;46237 B15552.103;46246 B15552.147;4630\
    7 B15552.104;45754 B15552.124;46312 B15552.107;46320 B15552.125;46358 B15552.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-329605) 67108864, degreeTerms% "13426 1;13429 -\
    1;22876 -1;29058 -1;29079 -1;33900 -1;23944 -1;33895 -1;33907 -1;39811 -1;38228 -1;39372 -1;39\
    409 -1;40602 -1;44156 -1;44242 -1;44269 -1;44580 -1;31577 -1;39403 -1;39413 -1;44272 -1;34437 \
    -1;40597 -1;40609 -1;44585 -1;45667 -1;46241 -1;46253 -1;46315 -1;45754 -1;46312 -1;46320 -1;4\
    6358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13429 B15552.126;22876 B15552.141;29058 B15552.81;29079 B15552.140;33900 B15552.82;23944 B1555\
    2.112;33895 B15552.83;33907 B15552.113;39811 B15552.84;38228 B15552.129;39372 B15552.89;39409 \
    B15552.130;40602 B15552.90;44156 B15552.116;44242 B15552.91;44269 B15552.117;44580 B15552.92;3\
    1577 B15552.137;39403 B15552.97;39413 B15552.138;44272 B15552.98;34437 B15552.120;40597 B15552\
    .99;40609 B15552.121;44585 B15552.100;45667 B15552.133;46241 B15552.105;46253 B15552.134;4631\
    5 B15552.106;45754 B15552.124;46312 B15552.107;46320 B15552.125;46358 B15552.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-686269) 67108864, degreeTerms% "13426 1;13428 -\
    1;30767 -1;31553 -1;31576 -1;34432 -1;38199 -1;39361 -1;39402 -1;40593 -1;38228 -1;39372 -1;39\
    409 -1;40602 -1;44156 -1;44242 -1;44269 -1;44580 -1;44300 -1;45646 -1;45664 -1;45748 -1;45652 \
    -1;46237 -1;46246 -1;46307 -1;45667 -1;46241 -1;46253 -1;46315 -1;45754 -1;46312 -1;46320 -1;4\
    6358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13428 B15552.126;30767 B15552.127;31553 B15552.85;31576 B15552.128;34432 B15552.86;38199 B1555\
    2.114;39361 B15552.87;39402 B15552.115;40593 B15552.88;38228 B15552.129;39372 B15552.89;39409 \
    B15552.130;40602 B15552.90;44156 B15552.116;44242 B15552.91;44269 B15552.117;44580 B15552.92;4\
    4300 B15552.143;45646 B15552.101;45664 B15552.132;45748 B15552.102;45652 B15552.122;46237 B155\
    52.103;46246 B15552.147;46307 B15552.104;45667 B15552.133;46241 B15552.105;46253 B15552.134;46\
    315 B15552.106;45754 B15552.124;46312 B15552.107;46320 B15552.125;46358 B15552.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-148091) 8388608, degreeTerms% "13426 1;1342\
    7 -1;30752 -1;38183 -1;38218 -1;44161 -1;31557 -1;39365 -1;39379 -1;44248 -1;31577 -1;3940\
    3 -1;39413 -1;44272 -1;34437 -1;40597 -1;40609 -1;44585 -1;44300 -1;45646 -1;45664 -1;4574\
    8 -1;45652 -1;46237 -1;46246 -1;46307 -1;45667 -1;46241 -1;46253 -1;46315 -1;45754 -1;4631\
    2 -1;46320 -1;46358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13427 B15552.126;30752 B15552.135;38183 B15552.93;38218 B15552.136;44161 B15552.94;31557 B1555\
    2.118;39365 B15552.95;39379 B15552.119;44248 B15552.96;31577 B15552.137;39403 B15552.97;39413 \
    B15552.138;44272 B15552.98;34437 B15552.120;40597 B15552.99;40609 B15552.121;44585 B15552.100;\
    44300 B15552.143;45646 B15552.101;45664 B15552.132;45748 B15552.102;45652 B15552.122;46237 B15\
    552.103;46246 B15552.147;46307 B15552.104;45667 B15552.133;46241 B15552.105;46253 B15552.134;4\
    6315 B15552.106;45754 B15552.124;46312 B15552.107;46320 B15552.125;46358 B15552.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-814413) 33554432, degreeTerms% "13433 1;13435 -\
    1;22856 -1;23941 -1;29044 -1;33891 -3;29060 -1;39812 -1;31555 -1;34434 -1;39363 -2;40595 -3;39\
    373 -2;44244 -3;44582 -2;38200 -1;44158 -1;45648 -1;45750 -1;46238 -1;46309 -3;46242 -1;46359 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13435 B15552.150;22856 B15552.77;23941 B15552.78;29044 B15552.79;33891 B15552.80;29060 B15552.\
    81;33891 B15552.151;33891 B15552.83;39812 B15552.84;31555 B15552.85;34434 B15552.86;39363 B155\
    52.87;40595 B15552.88;39373 B15552.89;40595 B15552.152;44244 B15552.91;44582 B15552.92;38200 B\
    15552.93;44158 B15552.94;39363 B15552.95;44244 B15552.96;39373 B15552.97;44244 B15552.153;4059\
    5 B15552.99;44582 B15552.100;45648 B15552.101;45750 B15552.102;46238 B15552.103;46309 B15552.1\
    04;46242 B15552.105;46309 B15552.154;46309 B15552.107;46359 B15552.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-814413) 33554432, degreeTerms% "13433 1;13435 -\
    1;22856 -1;23941 -1;29060 -1;33891 -3;29044 -1;39812 -1;31555 -1;34434 -1;39373 -2;40595 -3;39\
    363 -2;44244 -3;44582 -2;38200 -1;44158 -1;45648 -1;45750 -1;46242 -1;46309 -3;46238 -1;46359 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13435 B15552.150;22856 B15552.77;23941 B15552.78;29044 B15552.79;33891 B15552.80;29060 B15552.\
    81;33891 B15552.151;33891 B15552.83;39812 B15552.84;31555 B15552.85;34434 B15552.86;39363 B155\
    52.87;40595 B15552.88;39373 B15552.89;40595 B15552.152;44244 B15552.91;44582 B15552.92;38200 B\
    15552.93;44158 B15552.94;39363 B15552.95;44244 B15552.96;39373 B15552.97;44244 B15552.153;4059\
    5 B15552.99;44582 B15552.100;45648 B15552.101;45750 B15552.102;46238 B15552.103;46309 B15552.1\
    04;46242 B15552.105;46309 B15552.154;46309 B15552.107;46359 B15552.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-814413) 33554432, degreeTerms% "13433 1;13435 -\
    1;22856 -1;29044 -1;29060 -1;33891 -3;23941 -1;39812 -1;38200 -1;39363 -2;39373 -2;40595 -3;44\
    158 -1;44244 -3;44582 -2;31555 -1;34434 -1;45648 -1;46238 -1;46242 -1;46309 -3;45750 -1;46359 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13435 B15552.150;22856 B15552.77;23941 B15552.78;29044 B15552.79;33891 B15552.80;29060 B15552.\
    81;33891 B15552.151;33891 B15552.83;39812 B15552.84;31555 B15552.85;34434 B15552.86;39363 B155\
    52.87;40595 B15552.88;39373 B15552.89;40595 B15552.152;44244 B15552.91;44582 B15552.92;38200 B\
    15552.93;44158 B15552.94;39363 B15552.95;44244 B15552.96;39373 B15552.97;44244 B15552.153;4059\
    5 B15552.99;44582 B15552.100;45648 B15552.101;45750 B15552.102;46238 B15552.103;46309 B15552.1\
    04;46242 B15552.105;46309 B15552.154;46309 B15552.107;46359 B15552.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-814413) 33554432, degreeTerms% "13433 1;13435 -\
    1;22856 -1;29060 -1;29044 -1;33891 -3;23941 -1;39812 -1;38200 -1;39373 -2;39363 -2;40595 -3;44\
    158 -1;44244 -3;44582 -2;31555 -1;34434 -1;45648 -1;46242 -1;46238 -1;46309 -3;45750 -1;46359 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13435 B15552.150;22856 B15552.77;23941 B15552.78;29044 B15552.79;33891 B15552.80;29060 B15552.\
    81;33891 B15552.151;33891 B15552.83;39812 B15552.84;31555 B15552.85;34434 B15552.86;39363 B155\
    52.87;40595 B15552.88;39373 B15552.89;40595 B15552.152;44244 B15552.91;44582 B15552.92;38200 B\
    15552.93;44158 B15552.94;39363 B15552.95;44244 B15552.96;39373 B15552.97;44244 B15552.153;4059\
    5 B15552.99;44582 B15552.100;45648 B15552.101;45750 B15552.102;46238 B15552.103;46309 B15552.1\
    04;46242 B15552.105;46309 B15552.154;46309 B15552.107;46359 B15552.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-958449) 67108864, degreeTerms% "13433 1;13434 -\
    1;30769 -1;31555 -2;34434 -1;38200 -2;39363 -2;39373 -2;40595 -2;44158 -1;44244 -2;44582 -1;44\
    313 -1;45648 -4;45750 -2;46238 -2;46242 -2;46309 -4;46359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13434 B15552.145;30769 B15552.127;31555 B15552.85;31555 B15552.155;34434 B15552.86;38200 B1555\
    2.114;39363 B15552.87;39373 B15552.115;40595 B15552.88;38200 B15552.156;39373 B15552.89;39363 \
    B15552.130;40595 B15552.152;44158 B15552.116;44244 B15552.91;44244 B15552.157;44582 B15552.92;\
    44313 B15552.131;45648 B15552.101;45648 B15552.158;45750 B15552.102;45648 B15552.122;46238 B15\
    552.103;46242 B15552.123;46309 B15552.104;45648 B15552.159;46242 B15552.105;46238 B15552.134;4\
    6309 B15552.154;45750 B15552.124;46309 B15552.107;46309 B15552.160;46359 B15552.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-958449) 67108864, degreeTerms% "13433 1;13434 -\
    1;30769 -1;38200 -2;44158 -1;31555 -2;39363 -2;39373 -2;44244 -2;34434 -1;40595 -2;44582 -1;44\
    313 -1;45648 -4;45750 -2;46238 -2;46242 -2;46309 -4;46359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13434 B15552.145;30769 B15552.127;31555 B15552.85;31555 B15552.155;34434 B15552.86;38200 B1555\
    2.114;39363 B15552.87;39373 B15552.115;40595 B15552.88;38200 B15552.156;39373 B15552.89;39363 \
    B15552.130;40595 B15552.152;44158 B15552.116;44244 B15552.91;44244 B15552.157;44582 B15552.92;\
    44313 B15552.131;45648 B15552.101;45648 B15552.158;45750 B15552.102;45648 B15552.122;46238 B15\
    552.103;46242 B15552.123;46309 B15552.104;45648 B15552.159;46242 B15552.105;46238 B15552.134;4\
    6309 B15552.154;45750 B15552.124;46309 B15552.107;46309 B15552.160;46359 B15552.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-567337) 67108864, degreeTerms% "13436 1;13\
    442 -1;22857 -1;23942 -1;29045 -1;33893 -1;29064 -1;33903 -1;33897 -1;39814 -1;31556 -1;34\
    436 -1;39364 -1;40596 -1;39375 -1;40605 -1;44245 -1;44583 -1;38195 -1;44162 -1;39368 -1;44\
    250 -1;39406 -1;44274 -1;40599 -1;44587 -1;45649 -1;45751 -1;46239 -1;46310 -1;46244 -1;46\
    317 -1;46313 -1;46360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13442 B15552.126;22857 B15552.77;23942 B15552.78;29045 B15552.79;33893 B15552.80;29064 B15552.\
    81;33903 B15552.82;33897 B15552.83;39814 B15552.84;31556 B15552.85;34436 B15552.86;39364 B1555\
    2.87;40596 B15552.88;39375 B15552.89;40605 B15552.90;44245 B15552.91;44583 B15552.92;38195 B15\
    552.93;44162 B15552.94;39368 B15552.95;44250 B15552.96;39406 B15552.97;44274 B15552.98;40599 B\
    15552.99;44587 B15552.100;45649 B15552.101;45751 B15552.102;46239 B15552.103;46310 B15552.104;\
    46244 B15552.105;46317 B15552.106;46313 B15552.107;46360 B15552.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1932935) 67108864, degreeTerms% "13436 1;1\
    3441 -1;22863 -1;23942 -1;29061 -1;33893 -1;29070 -1;33903 -1;33905 -1;39814 -1;31569 -1;3\
    4436 -1;39392 -1;40596 -1;39393 -1;40605 -1;44261 -1;44583 -1;38189 -1;44162 -1;39376 -1;4\
    4250 -1;39410 -1;44274 -1;40606 -1;44587 -1;45656 -1;45751 -1;46245 -1;46310 -1;46248 -1;4\
    6317 -1;46319 -1;46360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13441 B15552.126;22863 B15552.139;23942 B15552.78;29061 B15552.146;33893 B15552.80;29070 B1555\
    2.140;33903 B15552.82;33905 B15552.113;39814 B15552.84;31569 B15552.128;34436 B15552.86;39392 \
    B15552.115;40596 B15552.88;39393 B15552.130;40605 B15552.90;44261 B15552.117;44583 B15552.92;3\
    8189 B15552.136;44162 B15552.94;39376 B15552.119;44250 B15552.96;39410 B15552.138;44274 B15552\
    .98;40606 B15552.121;44587 B15552.100;45656 B15552.132;45751 B15552.102;46245 B15552.147;4631\
    0 B15552.104;46248 B15552.134;46317 B15552.106;46319 B15552.125;46360 B15552.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3975069) 67108864, degreeTerms% "13436 1;1\
    3440 -1;22860 -1;29045 -1;29061 -1;33893 -1;23945 -1;33897 -1;33905 -1;39814 -1;38201 -1;3\
    9364 -1;39392 -1;40596 -1;44159 -1;44245 -1;44261 -1;44583 -1;31558 -1;39368 -1;39376 -1;4\
    4250 -1;34438 -1;40599 -1;40606 -1;44587 -1;45653 -1;46239 -1;46245 -1;46310 -1;45755 -1;4\
    6313 -1;46319 -1;46360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13440 B15552.126;22860 B15552.110;29045 B15552.79;29061 B15552.146;33893 B15552.80;23945 B1555\
    2.112;33897 B15552.83;33905 B15552.113;39814 B15552.84;38201 B15552.114;39364 B15552.87;39392 \
    B15552.115;40596 B15552.88;44159 B15552.116;44245 B15552.91;44261 B15552.117;44583 B15552.92;3\
    1558 B15552.118;39368 B15552.95;39376 B15552.119;44250 B15552.96;34438 B15552.120;40599 B15552\
    .99;40606 B15552.121;44587 B15552.100;45653 B15552.122;46239 B15552.103;46245 B15552.147;4631\
    0 B15552.104;45755 B15552.124;46313 B15552.107;46319 B15552.125;46360 B15552.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1075153) 33554432, degreeTerms% "13436 1;1\
    3439 -1;22877 -1;29064 -1;29070 -1;33903 -1;23945 -1;33897 -1;33905 -1;39814 -1;38230 -1;3\
    9375 -1;39393 -1;40605 -1;44159 -1;44245 -1;44261 -1;44583 -1;31578 -1;39406 -1;39410 -1;4\
    4274 -1;34438 -1;40599 -1;40606 -1;44587 -1;45668 -1;46244 -1;46248 -1;46317 -1;45755 -1;4\
    6313 -1;46319 -1;46360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13439 B15552.126;22877 B15552.141;29064 B15552.81;29070 B15552.140;33903 B15552.82;23945 B1555\
    2.112;33897 B15552.83;33905 B15552.113;39814 B15552.84;38230 B15552.129;39375 B15552.89;39393 \
    B15552.130;40605 B15552.90;44159 B15552.116;44245 B15552.91;44261 B15552.117;44583 B15552.92;3\
    1578 B15552.137;39406 B15552.97;39410 B15552.138;44274 B15552.98;34438 B15552.120;40599 B15552\
    .99;40606 B15552.121;44587 B15552.100;45668 B15552.133;46244 B15552.105;46248 B15552.134;4631\
    7 B15552.106;45755 B15552.124;46313 B15552.107;46319 B15552.125;46360 B15552.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-32741) 16777216, degreeTerms% "13436 1;13438 -\
    1;30770 -1;31556 -1;31569 -1;34436 -1;38201 -1;39364 -1;39392 -1;40596 -1;38230 -1;39375 -1;39\
    393 -1;40605 -1;44159 -1;44245 -1;44261 -1;44583 -1;44301 -1;45649 -1;45656 -1;45751 -1;45653 \
    -1;46239 -1;46245 -1;46310 -1;45668 -1;46244 -1;46248 -1;46317 -1;45755 -1;46313 -1;46319 -1;4\
    6360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13438 B15552.126;30770 B15552.127;31556 B15552.85;31569 B15552.128;34436 B15552.86;38201 B1555\
    2.114;39364 B15552.87;39392 B15552.115;40596 B15552.88;38230 B15552.129;39375 B15552.89;39393 \
    B15552.130;40605 B15552.90;44159 B15552.116;44245 B15552.91;44261 B15552.117;44583 B15552.92;4\
    4301 B15552.161;45649 B15552.101;45656 B15552.132;45751 B15552.102;45653 B15552.122;46239 B155\
    52.103;46245 B15552.147;46310 B15552.104;45668 B15552.133;46244 B15552.105;46248 B15552.134;46\
    317 B15552.106;45755 B15552.124;46313 B15552.107;46319 B15552.125;46360 B15552.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-283835) 8388608, degreeTerms% "13436 1;13437 -\
    1;30753 -1;38195 -1;38189 -1;44162 -1;31558 -1;39368 -1;39376 -1;44250 -1;31578 -1;39406 -1;39\
    410 -1;44274 -1;34438 -1;40599 -1;40606 -1;44587 -1;44301 -1;45649 -1;45656 -1;45751 -1;45653 \
    -1;46239 -1;46245 -1;46310 -1;45668 -1;46244 -1;46248 -1;46317 -1;45755 -1;46313 -1;46319 -1;4\
    6360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13437 B15552.126;30753 B15552.162;38195 B15552.93;38189 B15552.136;44162 B15552.94;31558 B1555\
    2.118;39368 B15552.95;39376 B15552.119;44250 B15552.96;31578 B15552.137;39406 B15552.97;39410 \
    B15552.138;44274 B15552.98;34438 B15552.120;40599 B15552.99;40606 B15552.121;44587 B15552.100;\
    44301 B15552.161;45649 B15552.101;45656 B15552.132;45751 B15552.102;45653 B15552.122;46239 B15\
    552.103;46245 B15552.147;46310 B15552.104;45668 B15552.133;46244 B15552.105;46248 B15552.134;4\
    6317 B15552.106;45755 B15552.124;46313 B15552.107;46319 B15552.125;46360 B15552.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15712


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13443 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-410155) 67108864, degreeTerms% "13443 1;13448 -\
    1;22861 -1;23946 -1;29066 -2;33916 -2;33926 -1;39821 -1;31568 -1;34448 -1;39391 -2;40611 -2;44\
    260 -1;44588 -1;38182 -1;44172 -1;39421 -2;44290 -2;40616 -1;44596 -1;45655 -1;45757 -1;46247 \
    -2;46321 -2;46329 -1;46361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13448 B15552.126;22861 B15552.77;23946 B15552.78;29066 B15552.79;33916 B15552.80;29066 B15552.\
    81;33916 B15552.82;33926 B15552.83;39821 B15552.84;31568 B15552.85;34448 B15552.86;39391 B1555\
    2.87;40611 B15552.88;39391 B15552.89;40611 B15552.90;44260 B15552.91;44588 B15552.92;38182 B15\
    552.93;44172 B15552.94;39421 B15552.95;44290 B15552.96;39421 B15552.97;44290 B15552.98;40616 B\
    15552.99;44596 B15552.100;45655 B15552.101;45757 B15552.102;46247 B15552.103;46321 B15552.104;\
    46247 B15552.105;46321 B15552.106;46329 B15552.107;46361 B15552.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13443 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-71405) 16777216, degreeTerms% "13443 1;1344\
    7 -1;22878 -1;23946 -1;29080 -2;33916 -2;33931 -1;39821 -1;31581 -1;34448 -1;39415 -2;4061\
    1 -2;44276 -1;44588 -1;38215 -1;44172 -1;39433 -2;44290 -2;40623 -1;44596 -1;45670 -1;4575\
    7 -1;46254 -2;46321 -2;46331 -1;46361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13447 B15552.126;22878 B15552.139;23946 B15552.78;29080 B15552.111;33916 B15552.80;29080 B1555\
    2.140;33916 B15552.82;33931 B15552.113;39821 B15552.84;31581 B15552.128;34448 B15552.86;39415 \
    B15552.115;40611 B15552.88;39415 B15552.130;40611 B15552.90;44276 B15552.117;44588 B15552.92;3\
    8215 B15552.136;44172 B15552.94;39433 B15552.119;44290 B15552.96;39433 B15552.138;44290 B15552\
    .98;40623 B15552.121;44596 B15552.100;45670 B15552.132;45757 B15552.102;46254 B15552.123;4632\
    1 B15552.104;46254 B15552.134;46321 B15552.106;46331 B15552.125;46361 B15552.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13443 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-252075) 67108864, degreeTerms% "13443 1;13446 -\
    1;22883 -1;29066 -1;29080 -1;33916 -1;23954 -1;33926 -1;33931 -1;39821 -1;38231 -1;39391 -1;39\
    415 -1;40611 -1;44164 -1;44260 -1;44276 -1;44588 -1;31585 -1;39421 -1;39433 -1;44290 -1;34453 \
    -1;40616 -1;40623 -1;44596 -1;45682 -1;46247 -1;46254 -1;46321 -1;45770 -1;46329 -1;46331 -1;4\
    6361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13446 B15552.142;22883 B15552.110;29066 B15552.79;29080 B15552.111;33916 B15552.80;23954 B1555\
    2.112;33926 B15552.83;33931 B15552.113;39821 B15552.84;38231 B15552.114;39391 B15552.87;39415 \
    B15552.115;40611 B15552.88;44164 B15552.116;44260 B15552.91;44276 B15552.117;44588 B15552.92;3\
    1585 B15552.118;39421 B15552.95;39433 B15552.119;44290 B15552.96;34453 B15552.120;40616 B15552\
    .99;40623 B15552.121;44596 B15552.100;45682 B15552.122;46247 B15552.103;46254 B15552.123;4632\
    1 B15552.104;45770 B15552.124;46329 B15552.107;46331 B15552.125;46361 B15552.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-252075) 67108864, degreeTerms% "13443 1;13446 -\
    1;22883 -1;29066 -1;29080 -1;33916 -1;23954 -1;33926 -1;33931 -1;39821 -1;38231 -1;39391 -1;39\
    415 -1;40611 -1;44164 -1;44260 -1;44276 -1;44588 -1;31585 -1;39421 -1;39433 -1;44290 -1;34453 \
    -1;40616 -1;40623 -1;44596 -1;45682 -1;46247 -1;46254 -1;46321 -1;45770 -1;46329 -1;46331 -1;4\
    6361 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13443 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-9197) 1048576, degreeTerms% "13443 1;13445 \
    -1;30772 -1;31568 -1;31581 -1;34448 -1;38231 -2;39391 -2;39415 -2;40611 -2;44164 -1;44260 \
    -1;44276 -1;44588 -1;44294 -1;45655 -1;45670 -1;45757 -1;45682 -2;46247 -2;46254 -2;46321 \
    -2;45770 -1;46329 -1;46331 -1;46361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13445 B15552.126;30772 B15552.127;31568 B15552.85;31581 B15552.128;34448 B15552.86;38231 B1555\
    2.114;39391 B15552.87;39415 B15552.115;40611 B15552.88;38231 B15552.129;39391 B15552.89;39415 \
    B15552.130;40611 B15552.90;44164 B15552.116;44260 B15552.91;44276 B15552.117;44588 B15552.92;4\
    4294 B15552.143;45655 B15552.101;45670 B15552.132;45757 B15552.102;45682 B15552.122;46247 B155\
    52.103;46254 B15552.123;46321 B15552.104;45682 B15552.133;46247 B15552.105;46254 B15552.134;46\
    321 B15552.106;45770 B15552.124;46329 B15552.107;46331 B15552.125;46361 B15552.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13443 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-71579) 33554432, degreeTerms% "13443 1;1344\
    4 -1;30748 -1;38182 -1;38215 -1;44172 -1;31585 -2;39421 -2;39433 -2;44290 -2;34453 -1;4061\
    6 -1;40623 -1;44596 -1;44294 -1;45655 -1;45670 -1;45757 -1;45682 -2;46247 -2;46254 -2;4632\
    1 -2;45770 -1;46329 -1;46331 -1;46361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13444 B15552.126;30748 B15552.135;38182 B15552.93;38215 B15552.136;44172 B15552.94;31585 B1555\
    2.118;39421 B15552.95;39433 B15552.119;44290 B15552.96;31585 B15552.137;39421 B15552.97;39433 \
    B15552.138;44290 B15552.98;34453 B15552.120;40616 B15552.99;40623 B15552.121;44596 B15552.100;\
    44294 B15552.143;45655 B15552.101;45670 B15552.132;45757 B15552.102;45682 B15552.122;46247 B15\
    552.103;46254 B15552.123;46321 B15552.104;45682 B15552.133;46247 B15552.105;46254 B15552.134;4\
    6321 B15552.106;45770 B15552.124;46329 B15552.107;46331 B15552.125;46361 B15552.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13449 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-847135) 33554432, degreeTerms% "13449 1;13453 -\
    1;22864 -1;23948 -1;29071 -2;33917 -2;33928 -1;39822 -1;31570 -1;34449 -1;39394 -2;40612 -2;44\
    262 -1;44589 -1;38186 -1;44174 -1;39424 -2;44291 -2;40618 -1;44597 -1;45657 -1;45758 -1;46249 \
    -2;46322 -2;46330 -1;46362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13453 B15552.76;22864 B15552.77;23948 B15552.78;29071 B15552.79;33917 B15552.80;29071 B15552.8\
    1;33917 B15552.82;33928 B15552.83;39822 B15552.84;31570 B15552.85;34449 B15552.86;39394 B15552\
    .87;40612 B15552.88;39394 B15552.89;40612 B15552.90;44262 B15552.91;44589 B15552.92;38186 B155\
    52.93;44174 B15552.94;39424 B15552.95;44291 B15552.96;39424 B15552.97;44291 B15552.98;40618 B1\
    5552.99;44597 B15552.100;45657 B15552.101;45758 B15552.102;46249 B15552.103;46322 B15552.104;4\
    6249 B15552.105;46322 B15552.106;46330 B15552.107;46362 B15552.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-847135) 33554432, degreeTerms% "13449 1;13453 -\
    1;22864 -1;23948 -1;29071 -2;33917 -2;33928 -1;39822 -1;31570 -1;34449 -1;39394 -2;40612 -2;44\
    262 -1;44589 -1;38186 -1;44174 -1;39424 -2;44291 -2;40618 -1;44597 -1;45657 -1;45758 -1;46249 \
    -2;46322 -2;46330 -1;46362 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13449 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-17227) 2097152, degreeTerms% "13449 1;1345\
    2 -1;22884 -1;29071 -2;33917 -1;23955 -1;33928 -2;39822 -1;38232 -1;39394 -2;40612 -1;4416\
    5 -1;44262 -2;44589 -1;31586 -1;39424 -2;44291 -1;34454 -1;40618 -2;44597 -1;45683 -1;4624\
    9 -2;46322 -1;45771 -1;46330 -2;46362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13452 B15552.109;22884 B15552.110;29071 B15552.79;29071 B15552.111;33917 B15552.80;23955 B1555\
    2.112;33928 B15552.83;33928 B15552.113;39822 B15552.84;38232 B15552.114;39394 B15552.87;39394 \
    B15552.115;40612 B15552.88;44165 B15552.116;44262 B15552.91;44262 B15552.117;44589 B15552.92;3\
    1586 B15552.118;39424 B15552.95;39424 B15552.119;44291 B15552.96;34454 B15552.120;40618 B15552\
    .99;40618 B15552.121;44597 B15552.100;45683 B15552.122;46249 B15552.103;46249 B15552.123;4632\
    2 B15552.104;45771 B15552.124;46330 B15552.107;46330 B15552.125;46362 B15552.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-17227) 2097152, degreeTerms% "13449 1;1345\
    2 -1;22884 -1;29071 -2;33917 -1;23955 -1;33928 -2;39822 -1;38232 -1;39394 -2;40612 -1;4416\
    5 -1;44262 -2;44589 -1;31586 -1;39424 -2;44291 -1;34454 -1;40618 -2;44597 -1;45683 -1;4624\
    9 -2;46322 -1;45771 -1;46330 -2;46362 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13449 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-710479) 16777216, degreeTerms% "13449 1;13451 \
    -1;30773 -1;31570 -2;34449 -1;38232 -2;39394 -4;40612 -2;44165 -1;44262 -2;44589 -1;44295 -1;4\
    5657 -2;45758 -1;45683 -2;46249 -4;46322 -2;45771 -1;46330 -2;46362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13451 B15552.126;30773 B15552.127;31570 B15552.85;31570 B15552.128;34449 B15552.86;38232 B1555\
    2.114;39394 B15552.87;39394 B15552.115;40612 B15552.88;38232 B15552.129;39394 B15552.89;39394 \
    B15552.130;40612 B15552.90;44165 B15552.116;44262 B15552.91;44262 B15552.117;44589 B15552.92;4\
    4295 B15552.143;45657 B15552.101;45657 B15552.132;45758 B15552.102;45683 B15552.122;46249 B155\
    52.103;46249 B15552.123;46322 B15552.104;45683 B15552.133;46249 B15552.105;46249 B15552.134;46\
    322 B15552.106;45771 B15552.124;46330 B15552.107;46330 B15552.125;46362 B15552.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13449 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1445089) 67108864, degreeTerms% "13449 1;1\
    3450 -1;30749 -1;38186 -2;44174 -1;31586 -2;39424 -4;44291 -2;34454 -1;40618 -2;44597 -1;4\
    4295 -1;45657 -2;45758 -1;45683 -2;46249 -4;46322 -2;45771 -1;46330 -2;46362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13450 B15552.126;30749 B15552.135;38186 B15552.93;38186 B15552.136;44174 B15552.94;31586 B1555\
    2.118;39424 B15552.95;39424 B15552.119;44291 B15552.96;31586 B15552.137;39424 B15552.97;39424 \
    B15552.138;44291 B15552.98;34454 B15552.120;40618 B15552.99;40618 B15552.121;44597 B15552.100;\
    44295 B15552.143;45657 B15552.101;45657 B15552.132;45758 B15552.102;45683 B15552.122;46249 B15\
    552.103;46249 B15552.123;46322 B15552.104;45683 B15552.133;46249 B15552.105;46249 B15552.134;4\
    6322 B15552.106;45771 B15552.124;46330 B15552.107;46330 B15552.125;46362 B15552.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-164965) 16777216, degreeTerms% "13454 1;13457 \
    -1;22866 -1;23951 -1;29068 -1;33919 -2;29072 -1;33921 -1;39823 -1;31571 -1;34450 -1;39395 -2;4\
    0613 -2;39398 -1;40615 -1;44265 -2;44591 -2;38190 -1;44167 -1;39416 -1;44279 -1;45660 -1;4576\
    1 -1;46250 -1;46324 -2;46251 -1;46325 -1;46363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13457 B15552.145;22866 B15552.77;23951 B15552.78;29068 B15552.79;33919 B15552.80;29072 B15552.\
    81;33921 B15552.82;33919 B15552.83;39823 B15552.84;31571 B15552.85;34450 B15552.86;39395 B1555\
    2.87;40613 B15552.88;39398 B15552.89;40615 B15552.90;44265 B15552.91;44591 B15552.92;38190 B15\
    552.93;44167 B15552.94;39395 B15552.95;44265 B15552.96;39416 B15552.97;44279 B15552.98;40613 B\
    15552.99;44591 B15552.100;45660 B15552.101;45761 B15552.102;46250 B15552.103;46324 B15552.104;\
    46251 B15552.105;46325 B15552.106;46324 B15552.107;46363 B15552.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-815699) 67108864, degreeTerms% "13454 1;13456 \
    -1;22880 -1;23951 -1;29072 -1;33919 -1;29081 -1;33921 -2;39823 -1;31582 -1;34450 -1;39416 -1;4\
    0613 -1;39419 -2;40615 -2;44279 -2;44591 -2;38219 -1;44167 -1;39398 -1;44265 -1;45673 -1;4576\
    1 -1;46251 -1;46324 -1;46255 -1;46325 -2;46363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13456 B15552.145;22880 B15552.139;23951 B15552.78;29072 B15552.146;33919 B15552.80;29081 B1555\
    2.140;33921 B15552.82;33921 B15552.113;39823 B15552.84;31582 B15552.128;34450 B15552.86;39416 \
    B15552.115;40613 B15552.88;39419 B15552.130;40615 B15552.90;44279 B15552.117;44591 B15552.92;3\
    8219 B15552.136;44167 B15552.94;39398 B15552.119;44265 B15552.96;39419 B15552.138;44279 B15552\
    .98;40615 B15552.121;44591 B15552.100;45673 B15552.132;45761 B15552.102;46251 B15552.147;4632\
    4 B15552.104;46255 B15552.134;46325 B15552.106;46325 B15552.125;46363 B15552.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-164965) 16777216, degreeTerms% "13454 1;13457 \
    -1;22866 -1;29068 -1;29072 -1;33919 -2;23951 -1;33921 -1;39823 -1;38190 -1;39395 -2;39416 -1;4\
    0613 -2;44167 -1;44265 -2;44279 -1;44591 -2;31571 -1;39398 -1;34450 -1;40615 -1;45660 -1;4625\
    0 -1;46251 -1;46324 -2;45761 -1;46325 -1;46363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13457 B15552.145;22866 B15552.77;23951 B15552.78;29068 B15552.79;33919 B15552.80;29072 B15552.\
    81;33921 B15552.82;33919 B15552.83;39823 B15552.84;31571 B15552.85;34450 B15552.86;39395 B1555\
    2.87;40613 B15552.88;39398 B15552.89;40615 B15552.90;44265 B15552.91;44591 B15552.92;38190 B15\
    552.93;44167 B15552.94;39395 B15552.95;44265 B15552.96;39416 B15552.97;44279 B15552.98;40613 B\
    15552.99;44591 B15552.100;45660 B15552.101;45761 B15552.102;46250 B15552.103;46324 B15552.104;\
    46251 B15552.105;46325 B15552.106;46324 B15552.107;46363 B15552.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-815699) 67108864, degreeTerms% "13454 1;13456 \
    -1;22880 -1;29072 -1;29081 -1;33921 -2;23951 -1;33919 -1;39823 -1;38219 -1;39398 -1;39419 -2;4\
    0615 -2;44167 -1;44265 -1;44279 -2;44591 -2;31582 -1;39416 -1;34450 -1;40613 -1;45673 -1;4625\
    1 -1;46255 -1;46325 -2;45761 -1;46324 -1;46363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13456 B15552.145;22880 B15552.139;23951 B15552.78;29072 B15552.146;33919 B15552.80;29081 B1555\
    2.140;33921 B15552.82;33921 B15552.113;39823 B15552.84;31582 B15552.128;34450 B15552.86;39416 \
    B15552.115;40613 B15552.88;39419 B15552.130;40615 B15552.90;44279 B15552.117;44591 B15552.92;3\
    8219 B15552.136;44167 B15552.94;39398 B15552.119;44265 B15552.96;39419 B15552.138;44279 B15552\
    .98;40615 B15552.121;44591 B15552.100;45673 B15552.132;45761 B15552.102;46251 B15552.147;4632\
    4 B15552.104;46255 B15552.134;46325 B15552.106;46325 B15552.125;46363 B15552.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15728


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-49597) 4194304, degreeTerms% "13454 1;1345\
    5 -1;30754 -1;31571 -1;31582 -1;34450 -1;38190 -1;39395 -1;39416 -1;40613 -1;38219 -1;3939\
    8 -1;39419 -1;40615 -1;44167 -1;44265 -1;44279 -1;44591 -1;44297 -1;45660 -2;45673 -2;4576\
    1 -2;46250 -1;46251 -2;46324 -2;46255 -1;46325 -2;46363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13455 B15552.145;30754 B15552.127;31571 B15552.85;31582 B15552.128;34450 B15552.86;38190 B1555\
    2.114;39395 B15552.87;39416 B15552.115;40613 B15552.88;38219 B15552.129;39398 B15552.89;39419 \
    B15552.130;40615 B15552.90;44167 B15552.116;44265 B15552.91;44279 B15552.117;44591 B15552.92;4\
    4297 B15552.131;45660 B15552.101;45673 B15552.132;45761 B15552.102;45660 B15552.122;46250 B155\
    52.103;46251 B15552.147;46324 B15552.104;45673 B15552.133;46251 B15552.105;46255 B15552.134;46\
    325 B15552.106;45761 B15552.124;46324 B15552.107;46325 B15552.125;46363 B15552.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-49597) 4194304, degreeTerms% "13454 1;1345\
    5 -1;30754 -1;38190 -1;38219 -1;44167 -1;31571 -1;39395 -1;39398 -1;44265 -1;31582 -1;3941\
    6 -1;39419 -1;44279 -1;34450 -1;40613 -1;40615 -1;44591 -1;44297 -1;45660 -2;45673 -2;4576\
    1 -2;46250 -1;46251 -2;46324 -2;46255 -1;46325 -2;46363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13455 B15552.145;30754 B15552.127;31571 B15552.85;31582 B15552.128;34450 B15552.86;38190 B1555\
    2.114;39395 B15552.87;39416 B15552.115;40613 B15552.88;38219 B15552.129;39398 B15552.89;39419 \
    B15552.130;40615 B15552.90;44167 B15552.116;44265 B15552.91;44279 B15552.117;44591 B15552.92;4\
    4297 B15552.131;45660 B15552.101;45673 B15552.132;45761 B15552.102;45660 B15552.122;46250 B155\
    52.103;46251 B15552.147;46324 B15552.104;45673 B15552.133;46251 B15552.105;46255 B15552.134;46\
    325 B15552.106;45761 B15552.124;46324 B15552.107;46325 B15552.125;46363 B15552.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-66559) 16777216, degreeTerms% "13458 1;1346\
    4 -1;22955 -1;23956 -1;29137 -1;33932 -1;29347 -1;34026 -1;35909 -1;40004 -1;31418 -1;3407\
    6 -1;38954 -1;40050 -1;39448 -1;40634 -1;44339 -1;44598 -1;38298 -1;44905 -1;40992 -1;4530\
    9 -1;41228 -1;45407 -1;42145 -1;46199 -1;45167 -1;45444 -1;45644 -1;46240 -1;46372 -1;4642\
    6 -1;46472 -1;46549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13464 B15552.163;22955 B15552.164;23956 B15552.165;29137 B15552.166;33932 B15552.167;29347 B15\
    552.168;34026 B15552.169;35909 B15552.170;40004 B15552.171;31418 B15552.172;34076 B15552.173;3\
    8954 B15552.174;40050 B15552.175;39448 B15552.176;40634 B15552.177;44339 B15552.178;44598 B155\
    52.179;38298 B15552.180;44905 B15552.181;40992 B15552.182;45309 B15552.183;41228 B15552.184;45\
    407 B15552.185;42145 B15552.186;46199 B15552.187;45167 B15552.188;45444 B15552.189;45644 B1555\
    2.190;46240 B15552.191;46372 B15552.192;46426 B15552.193;46472 B15552.194;46549 B15552.195"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-12405) 1048576, degreeTerms% "13458 1;1346\
    3 -1;22989 -1;23956 -1;29175 -1;33932 -1;31463 -1;34026 -1;38996 -1;40004 -1;29407 -1;3407\
    6 -1;35942 -1;40050 -1;39486 -1;40634 -1;44369 -1;44598 -1;38343 -1;44905 -1;41015 -1;4530\
    9 -1;45150 -1;45407 -1;45635 -1;46199 -1;41254 -1;45444 -1;42168 -1;46240 -1;46388 -1;4642\
    6 -1;46492 -1;46549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13463 B15552.163;22989 B15552.196;23956 B15552.165;29175 B15552.197;33932 B15552.167;31463 B15\
    552.198;34026 B15552.169;38996 B15552.199;40004 B15552.171;29407 B15552.200;34076 B15552.173;3\
    5942 B15552.201;40050 B15552.175;39486 B15552.202;40634 B15552.177;44369 B15552.203;44598 B155\
    52.179;38343 B15552.204;44905 B15552.181;41015 B15552.205;45309 B15552.183;45150 B15552.206;45\
    407 B15552.185;45635 B15552.207;46199 B15552.187;41254 B15552.208;45444 B15552.189;42168 B1555\
    2.209;46240 B15552.191;46388 B15552.210;46426 B15552.193;46492 B15552.211;46549 B15552.195"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1835283) 67108864, degreeTerms% "13458 1;13\
    462 -1;25695 -1;29137 -1;29175 -1;33932 -1;29765 -1;35909 -1;38996 -1;40004 -1;29775 -1;38\
    954 -1;35942 -1;40050 -1;40923 -1;44339 -1;44369 -1;44598 -1;29831 -1;40992 -1;41015 -1;45\
    309 -1;36174 -1;42145 -1;45635 -1;46199 -1;36189 -1;45644 -1;42168 -1;46240 -1;42243 -1;46\
    472 -1;46492 -1;46549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13462 B15552.163;25695 B15552.212;29137 B15552.166;29175 B15552.197;33932 B15552.167;29765 B15\
    552.213;35909 B15552.170;38996 B15552.199;40004 B15552.171;29775 B15552.214;38954 B15552.174;3\
    5942 B15552.201;40050 B15552.175;40923 B15552.215;44339 B15552.178;44369 B15552.203;44598 B155\
    52.179;29831 B15552.216;40992 B15552.182;41015 B15552.205;45309 B15552.183;36174 B15552.217;42\
    145 B15552.186;45635 B15552.207;46199 B15552.187;36189 B15552.218;45644 B15552.190;42168 B1555\
    2.209;46240 B15552.191;42243 B15552.219;46472 B15552.194;46492 B15552.211;46549 B15552.195"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1569037) 67108864, degreeTerms% "13458 1;13\
    461 -1;26195 -1;29347 -1;31463 -1;34026 -1;29765 -1;35909 -1;38996 -1;40004 -1;37085 -1;39\
    448 -1;39486 -1;40634 -1;40923 -1;44339 -1;44369 -1;44598 -1;33430 -1;41228 -1;45150 -1;45\
    407 -1;36174 -1;42145 -1;45635 -1;46199 -1;41919 -1;46372 -1;46388 -1;46426 -1;42243 -1;46\
    472 -1;46492 -1;46549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13461 B15552.163;26195 B15552.220;29347 B15552.168;31463 B15552.198;34026 B15552.169;29765 B15\
    552.213;35909 B15552.170;38996 B15552.199;40004 B15552.171;37085 B15552.221;39448 B15552.176;3\
    9486 B15552.202;40634 B15552.177;40923 B15552.215;44339 B15552.178;44369 B15552.203;44598 B155\
    52.179;33430 B15552.222;41228 B15552.184;45150 B15552.206;45407 B15552.185;36174 B15552.217;42\
    145 B15552.186;45635 B15552.207;46199 B15552.187;41919 B15552.223;46372 B15552.192;46388 B1555\
    2.210;46426 B15552.193;42243 B15552.219;46472 B15552.194;46492 B15552.211;46549 B15552.195"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-313905) 16777216, degreeTerms% "13458 1;13460 -\
    1;26210 -1;31418 -1;29407 -1;34076 -1;29775 -1;38954 -1;35942 -1;40050 -1;37085 -1;39448 -1;39\
    486 -1;40634 -1;40923 -1;44339 -1;44369 -1;44598 -1;33437 -1;45167 -1;41254 -1;45444 -1;36189 \
    -1;45644 -1;42168 -1;46240 -1;41919 -1;46372 -1;46388 -1;46426 -1;42243 -1;46472 -1;46492 -1;4\
    6549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13460 B15552.163;26210 B15552.224;31418 B15552.172;29407 B15552.200;34076 B15552.173;29775 B15\
    552.214;38954 B15552.174;35942 B15552.201;40050 B15552.175;37085 B15552.221;39448 B15552.176;3\
    9486 B15552.202;40634 B15552.177;40923 B15552.215;44339 B15552.178;44369 B15552.203;44598 B155\
    52.179;33437 B15552.225;45167 B15552.188;41254 B15552.208;45444 B15552.189;36189 B15552.218;45\
    644 B15552.190;42168 B15552.209;46240 B15552.191;41919 B15552.223;46372 B15552.192;46388 B1555\
    2.210;46426 B15552.193;42243 B15552.219;46472 B15552.194;46492 B15552.211;46549 B15552.195"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-71011) 4194304, degreeTerms% "13458 1;1345\
    9 -1;27005 -1;38298 -1;38343 -1;44905 -1;29831 -1;40992 -1;41015 -1;45309 -1;33430 -1;4122\
    8 -1;45150 -1;45407 -1;36174 -1;42145 -1;45635 -1;46199 -1;33437 -1;45167 -1;41254 -1;4544\
    4 -1;36189 -1;45644 -1;42168 -1;46240 -1;41919 -1;46372 -1;46388 -1;46426 -1;42243 -1;4647\
    2 -1;46492 -1;46549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13459 B15552.163;27005 B15552.226;38298 B15552.180;38343 B15552.204;44905 B15552.181;29831 B15\
    552.216;40992 B15552.182;41015 B15552.205;45309 B15552.183;33430 B15552.222;41228 B15552.184;4\
    5150 B15552.206;45407 B15552.185;36174 B15552.217;42145 B15552.186;45635 B15552.207;46199 B155\
    52.187;33437 B15552.225;45167 B15552.188;41254 B15552.208;45444 B15552.189;36189 B15552.218;45\
    644 B15552.190;42168 B15552.209;46240 B15552.191;41919 B15552.223;46372 B15552.192;46388 B1555\
    2.210;46426 B15552.193;42243 B15552.219;46472 B15552.194;46492 B15552.211;46549 B15552.195"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (222957) 33554432, degreeTerms% "13465 1;1347\
    1 -1;22956 -1;23957 -1;29138 -1;33933 -1;29348 -1;34027 -1;35911 -1;40006 -1;31408 -1;3406\
    9 -1;38955 -1;40051 -1;39437 -1;40626 -1;44340 -1;44600 -1;38299 -1;44906 -1;40998 -1;4531\
    0 -1;41231 -1;45410 -1;42154 -1;46202 -1;45135 -1;45441 -1;45647 -1;46243 -1;46373 -1;4642\
    7 -1;46482 -1;46550 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13471 B15552.163;22956 B15552.164;23957 B15552.165;29138 B15552.166;33933 B15552.167;29348 B15\
    552.168;34027 B15552.169;35911 B15552.170;40006 B15552.171;31408 B15552.172;34069 B15552.173;3\
    8955 B15552.174;40051 B15552.175;39437 B15552.176;40626 B15552.177;44340 B15552.178;44600 B155\
    52.179;38299 B15552.180;44906 B15552.181;40998 B15552.182;45310 B15552.183;41231 B15552.184;45\
    410 B15552.185;42154 B15552.186;46202 B15552.187;45135 B15552.227;45441 B15552.189;45647 B1555\
    2.190;46243 B15552.191;46373 B15552.228;46427 B15552.193;46482 B15552.194;46550 B15552.195"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-260009) 8388608, degreeTerms% "13465 1;1347\
    0 -1;22990 -1;23957 -1;29179 -1;33933 -1;31464 -1;34027 -1;38997 -1;40006 -1;29389 -1;3406\
    9 -1;35944 -1;40051 -1;39479 -1;40626 -1;44370 -1;44600 -1;38345 -1;44906 -1;41023 -1;4531\
    0 -1;45152 -1;45410 -1;45641 -1;46202 -1;41205 -1;45441 -1;42171 -1;46243 -1;46389 -1;4642\
    7 -1;46494 -1;46550 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13470 B15552.163;22990 B15552.196;23957 B15552.165;29179 B15552.197;33933 B15552.167;31464 B15\
    552.198;34027 B15552.169;38997 B15552.199;40006 B15552.171;29389 B15552.200;34069 B15552.173;3\
    5944 B15552.201;40051 B15552.175;39479 B15552.202;40626 B15552.177;44370 B15552.203;44600 B155\
    52.179;38345 B15552.204;44906 B15552.181;41023 B15552.205;45310 B15552.183;45152 B15552.206;45\
    410 B15552.185;45641 B15552.207;46202 B15552.187;41205 B15552.208;45441 B15552.189;42171 B1555\
    2.209;46243 B15552.191;46389 B15552.229;46427 B15552.193;46494 B15552.211;46550 B15552.195"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2864849) 33554432, degreeTerms% "13465 1;1\
    3469 -1;25700 -1;29138 -1;29179 -1;33933 -1;29773 -1;35911 -1;38997 -1;40006 -1;29778 -1;3\
    8955 -1;35944 -1;40051 -1;40929 -1;44340 -1;44370 -1;44600 -1;29839 -1;40998 -1;41023 -1;4\
    5310 -1;36181 -1;42154 -1;45641 -1;46202 -1;36192 -1;45647 -1;42171 -1;46243 -1;42252 -1;4\
    6482 -1;46494 -1;46550 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13469 B15552.163;25700 B15552.212;29138 B15552.166;29179 B15552.197;33933 B15552.167;29773 B15\
    552.213;35911 B15552.170;38997 B15552.199;40006 B15552.171;29778 B15552.214;38955 B15552.174;3\
    5944 B15552.201;40051 B15552.175;40929 B15552.215;44340 B15552.178;44370 B15552.203;44600 B155\
    52.179;29839 B15552.216;40998 B15552.182;41023 B15552.205;45310 B15552.183;36181 B15552.217;42\
    154 B15552.186;45641 B15552.207;46202 B15552.187;36192 B15552.218;45647 B15552.190;42171 B1555\
    2.209;46243 B15552.191;42252 B15552.219;46482 B15552.194;46494 B15552.211;46550 B15552.195"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2124633) 67108864, degreeTerms% "13465 1;1\
    3468 -1;26197 -1;29348 -1;31464 -1;34027 -1;29773 -1;35911 -1;38997 -1;40006 -1;37069 -1;3\
    9437 -1;39479 -1;40626 -1;40929 -1;44340 -1;44370 -1;44600 -1;33433 -1;41231 -1;45152 -1;4\
    5410 -1;36181 -1;42154 -1;45641 -1;46202 -1;41923 -1;46373 -1;46389 -1;46427 -1;42252 -1;4\
    6482 -1;46494 -1;46550 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13468 B15552.163;26197 B15552.220;29348 B15552.168;31464 B15552.198;34027 B15552.169;29773 B15\
    552.213;35911 B15552.170;38997 B15552.199;40006 B15552.171;37069 B15552.230;39437 B15552.176;3\
    9479 B15552.202;40626 B15552.177;40929 B15552.215;44340 B15552.178;44370 B15552.203;44600 B155\
    52.179;33433 B15552.222;41231 B15552.184;45152 B15552.206;45410 B15552.185;36181 B15552.217;42\
    154 B15552.186;45641 B15552.207;46202 B15552.187;41923 B15552.223;46373 B15552.228;46389 B1555\
    2.229;46427 B15552.193;42252 B15552.219;46482 B15552.194;46494 B15552.211;46550 B15552.195"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1351567) 67108864, degreeTerms% "13465 1;1\
    3467 -1;26177 -1;31408 -1;29389 -1;34069 -1;29778 -1;38955 -1;35944 -1;40051 -1;37069 -1;3\
    9437 -1;39479 -1;40626 -1;40929 -1;44340 -1;44370 -1;44600 -1;33402 -1;45135 -1;41205 -1;4\
    5441 -1;36192 -1;45647 -1;42171 -1;46243 -1;41923 -1;46373 -1;46389 -1;46427 -1;42252 -1;4\
    6482 -1;46494 -1;46550 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13467 B15552.163;26177 B15552.224;31408 B15552.172;29389 B15552.200;34069 B15552.173;29778 B15\
    552.214;38955 B15552.174;35944 B15552.201;40051 B15552.175;37069 B15552.230;39437 B15552.176;3\
    9479 B15552.202;40626 B15552.177;40929 B15552.215;44340 B15552.178;44370 B15552.203;44600 B155\
    52.179;33402 B15552.225;45135 B15552.227;41205 B15552.208;45441 B15552.189;36192 B15552.218;45\
    647 B15552.190;42171 B15552.209;46243 B15552.191;41923 B15552.223;46373 B15552.228;46389 B1555\
    2.229;46427 B15552.193;42252 B15552.219;46482 B15552.194;46494 B15552.211;46550 B15552.195"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-253779) 8388608, degreeTerms% "13465 1;13466 -\
    1;27009 -1;38299 -1;38345 -1;44906 -1;29839 -1;40998 -1;41023 -1;45310 -1;33433 -1;41231 -1;45\
    152 -1;45410 -1;36181 -1;42154 -1;45641 -1;46202 -1;33402 -1;45135 -1;41205 -1;45441 -1;36192 \
    -1;45647 -1;42171 -1;46243 -1;41923 -1;46373 -1;46389 -1;46427 -1;42252 -1;46482 -1;46494 -1;4\
    6550 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13466 B15552.163;27009 B15552.226;38299 B15552.180;38345 B15552.204;44906 B15552.181;29839 B15\
    552.216;40998 B15552.182;41023 B15552.205;45310 B15552.183;33433 B15552.222;41231 B15552.184;4\
    5152 B15552.206;45410 B15552.185;36181 B15552.217;42154 B15552.186;45641 B15552.207;46202 B155\
    52.187;33402 B15552.225;45135 B15552.227;41205 B15552.208;45441 B15552.189;36192 B15552.218;45\
    647 B15552.190;42171 B15552.209;46243 B15552.191;41923 B15552.223;46373 B15552.228;46389 B1555\
    2.229;46427 B15552.193;42252 B15552.219;46482 B15552.194;46494 B15552.211;46550 B15552.195"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13472 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (88303) 16777216, degreeTerms% "13472 1;1347\
    8 -1;22957 -1;23958 -1;29139 -1;33935 -1;29349 -1;34029 -1;35910 -1;40007 -1;31419 -1;3407\
    8 -1;38957 -1;40053 -1;39450 -1;40636 -1;44341 -1;44601 -1;38288 -1;44894 -1;40997 -1;4531\
    1 -1;41229 -1;45409 -1;42152 -1;46201 -1;45153 -1;45445 -1;45652 -1;46246 -1;46374 -1;4642\
    8 -1;46479 -1;46551 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13478 B15552.163;22957 B15552.164;23958 B15552.165;29139 B15552.166;33935 B15552.167;29349 B15\
    552.168;34029 B15552.169;35910 B15552.170;40007 B15552.171;31419 B15552.172;34078 B15552.173;3\
    8957 B15552.174;40053 B15552.175;39450 B15552.176;40636 B15552.177;44341 B15552.178;44601 B155\
    52.179;38288 B15552.180;44894 B15552.181;40997 B15552.182;45311 B15552.183;41229 B15552.184;45\
    409 B15552.185;42152 B15552.186;46201 B15552.187;45153 B15552.227;45445 B15552.189;45652 B1555\
    2.190;46246 B15552.191;46374 B15552.228;46428 B15552.193;46479 B15552.194;46551 B15552.195"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13472 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1251879) 67108864, degreeTerms% "13472 1;1\
    3477 -1;22991 -1;23958 -1;29180 -1;33935 -1;31465 -1;34029 -1;38998 -1;40007 -1;29408 -1;3\
    4078 -1;35946 -1;40053 -1;39487 -1;40636 -1;44371 -1;44601 -1;38328 -1;44894 -1;41021 -1;4\
    5311 -1;45151 -1;45409 -1;45640 -1;46201 -1;41256 -1;45445 -1;42177 -1;46246 -1;46392 -1;4\
    6428 -1;46497 -1;46551 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13477 B15552.163;22991 B15552.196;23958 B15552.165;29180 B15552.197;33935 B15552.167;31465 B15\
    552.198;34029 B15552.169;38998 B15552.199;40007 B15552.171;29408 B15552.200;34078 B15552.173;3\
    5946 B15552.201;40053 B15552.175;39487 B15552.202;40636 B15552.177;44371 B15552.203;44601 B155\
    52.179;38328 B15552.204;44894 B15552.181;41021 B15552.205;45311 B15552.183;45151 B15552.206;45\
    409 B15552.185;45640 B15552.207;46201 B15552.187;41256 B15552.208;45445 B15552.189;42177 B1555\
    2.209;46246 B15552.191;46392 B15552.210;46428 B15552.193;46497 B15552.211;46551 B15552.195"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15728
end
end
end

/- ENReplay.Batches.Degree.B0246 -/
section
/- ENReplay.Batches.Degree.B0246 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15744


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13472 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1083993) 16777216, degreeTerms% "13472 1;13\
    476 -1;25701 -1;29139 -1;29180 -1;33935 -1;29772 -1;35910 -1;38998 -1;40007 -1;29783 -1;38\
    957 -1;35946 -1;40053 -1;40931 -1;44341 -1;44371 -1;44601 -1;29834 -1;40997 -1;41021 -1;45\
    311 -1;36179 -1;42152 -1;45640 -1;46201 -1;36195 -1;45652 -1;42177 -1;46246 -1;42246 -1;46\
    479 -1;46497 -1;46551 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13476 B15744.0;25701 B15744.1;29139 B15744.2;29180 B15744.3;33935 B15744.4;29772 B15744.5;3591\
    0 B15744.6;38998 B15744.7;40007 B15744.8;29783 B15744.9;38957 B15744.10;35946 B15744.11;40053 \
    B15744.12;40931 B15744.13;44341 B15744.14;44371 B15744.15;44601 B15744.16;29834 B15744.17;4099\
    7 B15744.18;41021 B15744.19;45311 B15744.20;36179 B15744.21;42152 B15744.22;45640 B15744.23;46\
    201 B15744.24;36195 B15744.25;45652 B15744.26;42177 B15744.27;46246 B15744.28;42246 B15744.29;\
    46479 B15744.30;46497 B15744.31;46551 B15744.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13472 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1137863) 67108864, degreeTerms% "13472 1;13\
    475 -1;26196 -1;29349 -1;31465 -1;34029 -1;29772 -1;35910 -1;38998 -1;40007 -1;37086 -1;39\
    450 -1;39487 -1;40636 -1;40931 -1;44341 -1;44371 -1;44601 -1;33415 -1;41229 -1;45151 -1;45\
    409 -1;36179 -1;42152 -1;45640 -1;46201 -1;41912 -1;46374 -1;46392 -1;46428 -1;42246 -1;46\
    479 -1;46497 -1;46551 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13475 B15744.0;26196 B15744.33;29349 B15744.34;31465 B15744.35;34029 B15744.36;29772 B157\
      44.5;35910 B15744.6;38998 B15744.7;40007 B15744.8;37086 B15744.37;39450 B15744.38;39487 \
      B15744.39;40636 B15744.40;40931 B15744.13;44341 B15744.14;44371 B15744.15;44601 B15744.1\
      6;33415 B15744.41;41229 B15744.42;45151 B15744.43;45409 B15744.44;36179 B15744.21;42152 \
      B15744.22;45640 B15744.23;46201 B15744.24;41912 B15744.45;46374 B15744.46;46392 B15744.4\
      7;46428 B15744.48;42246 B15744.29;46479 B15744.30;46497 B15744.31;46551 B15744.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13472 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (23143) 33554432, degreeTerms% "13472 1;1347\
    4 -1;26212 -1;31419 -1;29408 -1;34078 -1;29783 -1;38957 -1;35946 -1;40053 -1;37086 -1;3945\
    0 -1;39487 -1;40636 -1;40931 -1;44341 -1;44371 -1;44601 -1;33423 -1;45153 -1;41256 -1;4544\
    5 -1;36195 -1;45652 -1;42177 -1;46246 -1;41912 -1;46374 -1;46392 -1;46428 -1;42246 -1;4647\
    9 -1;46497 -1;46551 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13474 B15744.0;26212 B15744.49;31419 B15744.50;29408 B15744.51;34078 B15744.52;29783 B15744.9;\
    38957 B15744.10;35946 B15744.11;40053 B15744.12;37086 B15744.37;39450 B15744.38;39487 B15744.3\
    9;40636 B15744.40;40931 B15744.13;44341 B15744.14;44371 B15744.15;44601 B15744.16;33423 B15744\
    .53;45153 B15744.54;41256 B15744.55;45445 B15744.56;36195 B15744.25;45652 B15744.26;42177 B157\
    44.27;46246 B15744.28;41912 B15744.45;46374 B15744.46;46392 B15744.47;46428 B15744.48;42246 B1\
    5744.29;46479 B15744.30;46497 B15744.31;46551 B15744.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13472 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (93161) 33554432, degreeTerms% "13472 1;1347\
    3 -1;26988 -1;38288 -1;38328 -1;44894 -1;29834 -1;40997 -1;41021 -1;45311 -1;33415 -1;4122\
    9 -1;45151 -1;45409 -1;36179 -1;42152 -1;45640 -1;46201 -1;33423 -1;45153 -1;41256 -1;4544\
    5 -1;36195 -1;45652 -1;42177 -1;46246 -1;41912 -1;46374 -1;46392 -1;46428 -1;42246 -1;4647\
    9 -1;46497 -1;46551 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13473 B15744.0;26988 B15744.57;38288 B15744.58;38328 B15744.59;44894 B15744.60;29834 B157\
      44.17;40997 B15744.18;41021 B15744.19;45311 B15744.20;33415 B15744.41;41229 B15744.42;45\
      151 B15744.43;45409 B15744.44;36179 B15744.21;42152 B15744.22;45640 B15744.23;46201 B157\
      44.24;33423 B15744.53;45153 B15744.54;41256 B15744.55;45445 B15744.56;36195 B15744.25;45\
      652 B15744.26;42177 B15744.27;46246 B15744.28;41912 B15744.45;46374 B15744.46;46392 B157\
      44.47;46428 B15744.48;42246 B15744.29;46479 B15744.30;46497 B15744.31;46551 B15744.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13479 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-154969) 33554432, degreeTerms% "13479 1;13483 -\
    1;22959 -1;23959 -1;29141 -1;33936 -1;29355 -1;34031 -2;35913 -1;40008 -2;31424 -1;38958 -1;39\
    452 -1;40637 -1;44342 -1;44602 -1;38304 -1;44907 -1;40994 -1;45312 -1;41232 -1;45415 -2;42147 \
    -1;46205 -2;45153 -1;45636 -1;46374 -1;46429 -1;46474 -1;46552 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13483 B15744.61;22959 B15744.62;23959 B15744.63;29141 B15744.2;33936 B15744.4;29355 B15744.34;\
    34031 B15744.36;35913 B15744.6;40008 B15744.8;31424 B15744.50;34031 B15744.52;38958 B15744.10;\
    40008 B15744.12;39452 B15744.38;40637 B15744.40;44342 B15744.14;44602 B15744.16;38304 B15744.5\
    8;44907 B15744.60;40994 B15744.18;45312 B15744.20;41232 B15744.42;45415 B15744.44;42147 B15744\
    .22;46205 B15744.24;45153 B15744.64;45415 B15744.65;45636 B15744.26;46205 B15744.28;46374 B157\
    44.66;46429 B15744.48;46474 B15744.30;46552 B15744.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13479 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-154969) 33554432, degreeTerms% "13479 1;13483 -\
    1;22959 -1;23959 -1;29141 -1;33936 -1;31424 -1;34031 -2;38958 -1;40008 -2;29355 -1;35913 -1;39\
    452 -1;40637 -1;44342 -1;44602 -1;38304 -1;44907 -1;40994 -1;45312 -1;45153 -1;45415 -2;45636 \
    -1;46205 -2;41232 -1;42147 -1;46374 -1;46429 -1;46474 -1;46552 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13483 B15744.61;22959 B15744.62;23959 B15744.63;29141 B15744.2;33936 B15744.4;29355 B15744.34;\
    34031 B15744.36;35913 B15744.6;40008 B15744.8;31424 B15744.50;34031 B15744.52;38958 B15744.10;\
    40008 B15744.12;39452 B15744.38;40637 B15744.40;44342 B15744.14;44602 B15744.16;38304 B15744.5\
    8;44907 B15744.60;40994 B15744.18;45312 B15744.20;41232 B15744.42;45415 B15744.44;42147 B15744\
    .22;46205 B15744.24;45153 B15744.64;45415 B15744.65;45636 B15744.26;46205 B15744.28;46374 B157\
    44.66;46429 B15744.48;46474 B15744.30;46552 B15744.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13479 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-30785) 2097152, degreeTerms% "13479 1;13482 -1;\
    25696 -1;29141 -2;33936 -1;29766 -2;35913 -2;38958 -2;40008 -2;40924 -1;44342 -2;44602 -1;2983\
    2 -1;40994 -2;45312 -1;36176 -2;42147 -2;45636 -2;46205 -2;42244 -1;46474 -2;46552 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13482 B15744.0;25696 B15744.1;29141 B15744.2;29141 B15744.3;33936 B15744.4;29766 B15744.5;3591\
    3 B15744.6;38958 B15744.7;40008 B15744.8;29766 B15744.9;38958 B15744.10;35913 B15744.11;40008 \
    B15744.12;40924 B15744.13;44342 B15744.14;44342 B15744.15;44602 B15744.16;29832 B15744.17;4099\
    4 B15744.18;40994 B15744.19;45312 B15744.20;36176 B15744.21;42147 B15744.22;45636 B15744.23;46\
    205 B15744.24;36176 B15744.25;45636 B15744.26;42147 B15744.27;46205 B15744.28;42244 B15744.29;\
    46474 B15744.30;46474 B15744.31;46552 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13479 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (59667) 33554432, degreeTerms% "13479 1;1348\
    1 -1;26198 -1;29355 -1;31424 -1;34031 -1;29766 -1;35913 -1;38958 -1;40008 -1;37087 -1;3945\
    2 -2;40637 -1;40924 -1;44342 -2;44602 -1;33432 -1;41232 -1;45153 -1;45415 -1;36176 -1;4214\
    7 -1;45636 -1;46205 -1;41920 -1;46374 -2;46429 -1;42244 -1;46474 -2;46552 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13481 B15744.61;26198 B15744.33;29355 B15744.34;31424 B15744.35;34031 B15744.36;29766 B15\
      744.5;35913 B15744.6;38958 B15744.7;40008 B15744.8;37087 B15744.37;39452 B15744.38;3945\
      2 B15744.39;40637 B15744.40;40924 B15744.13;44342 B15744.14;44342 B15744.15;44602 B15744\
      .16;33432 B15744.41;41232 B15744.42;45153 B15744.43;45415 B15744.44;36176 B15744.21;4214\
      7 B15744.22;45636 B15744.23;46205 B15744.24;41920 B15744.67;46374 B15744.66;46374 B15744\
      .47;46429 B15744.48;42244 B15744.29;46474 B15744.30;46474 B15744.31;46552 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13479 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (59667) 33554432, degreeTerms% "13479 1;1348\
    1 -1;26198 -1;31424 -1;29355 -1;34031 -1;29766 -1;38958 -1;35913 -1;40008 -1;37087 -1;3945\
    2 -2;40637 -1;40924 -1;44342 -2;44602 -1;33432 -1;45153 -1;41232 -1;45415 -1;36176 -1;4563\
    6 -1;42147 -1;46205 -1;41920 -1;46374 -2;46429 -1;42244 -1;46474 -2;46552 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13481 B15744.61;26198 B15744.33;29355 B15744.34;31424 B15744.35;34031 B15744.36;29766 B15\
      744.5;35913 B15744.6;38958 B15744.7;40008 B15744.8;37087 B15744.37;39452 B15744.38;3945\
      2 B15744.39;40637 B15744.40;40924 B15744.13;44342 B15744.14;44342 B15744.15;44602 B15744\
      .16;33432 B15744.41;41232 B15744.42;45153 B15744.43;45415 B15744.44;36176 B15744.21;4214\
      7 B15744.22;45636 B15744.23;46205 B15744.24;41920 B15744.67;46374 B15744.66;46374 B15744\
      .47;46429 B15744.48;42244 B15744.29;46474 B15744.30;46474 B15744.31;46552 B15744.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13479 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-338401) 16777216, degreeTerms% "13479 1;13480 -\
    1;27006 -1;38304 -2;44907 -1;29832 -1;40994 -2;45312 -1;33432 -2;41232 -2;45153 -2;45415 -2;36\
    176 -2;42147 -2;45636 -2;46205 -2;41920 -1;46374 -2;46429 -1;42244 -1;46474 -2;46552 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13480 B15744.0;27006 B15744.57;38304 B15744.58;38304 B15744.59;44907 B15744.60;29832 B157\
      44.17;40994 B15744.18;40994 B15744.19;45312 B15744.20;33432 B15744.41;41232 B15744.42;45\
      153 B15744.43;45415 B15744.44;36176 B15744.21;42147 B15744.22;45636 B15744.23;46205 B157\
      44.24;33432 B15744.53;45153 B15744.64;41232 B15744.55;45415 B15744.65;36176 B15744.25;45\
      636 B15744.26;42147 B15744.27;46205 B15744.28;41920 B15744.67;46374 B15744.66;46374 B157\
      44.47;46429 B15744.48;42244 B15744.29;46474 B15744.30;46474 B15744.31;46552 B15744.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13484 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-151911) 16777216, degreeTerms% "13484 1;13\
    490 -1;22960 -1;23960 -1;29145 -1;33937 -1;29351 -1;34030 -1;35915 -1;40009 -1;31425 -1;34\
    042 -1;38959 -1;40031 -1;39451 -1;40629 -1;44343 -1;44604 -1;38306 -1;44908 -1;41002 -1;45\
    313 -1;41201 -1;45412 -1;42150 -1;46208 -1;45163 -1;45424 -1;45651 -1;46219 -1;46377 -1;46\
    430 -1;46477 -1;46553 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13490 B15744.0;22960 B15744.62;23960 B15744.63;29145 B15744.2;33937 B15744.4;29351 B15744\
      .34;34030 B15744.36;35915 B15744.6;40009 B15744.8;31425 B15744.50;34042 B15744.52;38959 \
      B15744.10;40031 B15744.12;39451 B15744.38;40629 B15744.68;44343 B15744.14;44604 B15744.1\
      6;38306 B15744.58;44908 B15744.60;41002 B15744.18;45313 B15744.20;41201 B15744.42;45412 \
      B15744.44;42150 B15744.22;46208 B15744.24;45163 B15744.64;45424 B15744.56;45651 B15744.2\
      6;46219 B15744.69;46377 B15744.66;46430 B15744.48;46477 B15744.30;46553 B15744.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13484 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-257355) 16777216, degreeTerms% "13484 1;13\
    489 -1;22968 -1;23960 -1;29151 -1;33937 -1;31414 -1;34030 -1;38969 -1;40009 -1;29365 -1;34\
    042 -1;35929 -1;40031 -1;39441 -1;40629 -1;44352 -1;44604 -1;38313 -1;44908 -1;41019 -1;45\
    313 -1;45137 -1;45412 -1;45638 -1;46208 -1;41250 -1;45424 -1;42175 -1;46219 -1;46384 -1;46\
    430 -1;46498 -1;46553 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13489 B15744.0;22968 B15744.70;23960 B15744.63;29151 B15744.3;33937 B15744.4;31414 B15744\
      .35;34030 B15744.36;38969 B15744.7;40009 B15744.8;29365 B15744.51;34042 B15744.52;35929 \
      B15744.11;40031 B15744.12;39441 B15744.39;40629 B15744.68;44352 B15744.15;44604 B15744.1\
      6;38313 B15744.59;44908 B15744.60;41019 B15744.19;45313 B15744.20;45137 B15744.71;45412 \
      B15744.44;45638 B15744.23;46208 B15744.24;41250 B15744.55;45424 B15744.56;42175 B15744.2\
      7;46219 B15744.69;46384 B15744.72;46430 B15744.48;46498 B15744.31;46553 B15744.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13484 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2198963) 67108864, degreeTerms% "13484 1;1\
    3488 -1;25702 -1;29145 -1;29151 -1;33937 -1;29769 -1;35915 -1;38969 -1;40009 -1;29782 -1;3\
    8959 -1;35929 -1;40031 -1;40927 -1;44343 -1;44352 -1;44604 -1;29838 -1;41002 -1;41019 -1;4\
    5313 -1;36178 -1;42150 -1;45638 -1;46208 -1;36197 -1;45651 -1;42175 -1;46219 -1;42250 -1;4\
    6477 -1;46498 -1;46553 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13488 B15744.0;25702 B15744.1;29145 B15744.2;29151 B15744.3;33937 B15744.4;29769 B15744.5;3591\
    5 B15744.6;38969 B15744.7;40009 B15744.8;29782 B15744.9;38959 B15744.10;35929 B15744.11;40031 \
    B15744.12;40927 B15744.13;44343 B15744.14;44352 B15744.15;44604 B15744.16;29838 B15744.17;4100\
    2 B15744.18;41019 B15744.19;45313 B15744.20;36178 B15744.21;42150 B15744.22;45638 B15744.23;46\
    208 B15744.24;36197 B15744.25;45651 B15744.26;42175 B15744.27;46219 B15744.69;42250 B15744.29;\
    46477 B15744.30;46498 B15744.31;46553 B15744.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13484 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-7627) 16777216, degreeTerms% "13484 1;1348\
    7 -1;26174 -1;29351 -1;31414 -1;34030 -1;29769 -1;35915 -1;38969 -1;40009 -1;37067 -1;3945\
    1 -1;39441 -1;40629 -1;40927 -1;44343 -1;44352 -1;44604 -1;33400 -1;41201 -1;45137 -1;4541\
    2 -1;36178 -1;42150 -1;45638 -1;46208 -1;41922 -1;46377 -1;46384 -1;46430 -1;42250 -1;4647\
    7 -1;46498 -1;46553 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13487 B15744.0;26174 B15744.33;29351 B15744.34;31414 B15744.35;34030 B15744.36;29769 B157\
      44.5;35915 B15744.6;38969 B15744.7;40009 B15744.8;37067 B15744.37;39451 B15744.38;39441 \
      B15744.39;40629 B15744.68;40927 B15744.13;44343 B15744.14;44352 B15744.15;44604 B15744.1\
      6;33400 B15744.41;41201 B15744.42;45137 B15744.71;45412 B15744.44;36178 B15744.21;42150 \
      B15744.22;45638 B15744.23;46208 B15744.24;41922 B15744.67;46377 B15744.66;46384 B15744.7\
      2;46430 B15744.48;42250 B15744.29;46477 B15744.30;46498 B15744.31;46553 B15744.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13484 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1121237) 67108864, degreeTerms% "13484 1;1\
    3486 -1;26207 -1;31425 -1;29365 -1;34042 -1;29782 -1;38959 -1;35929 -1;40031 -1;37067 -1;3\
    9451 -1;39441 -1;40629 -1;40927 -1;44343 -1;44352 -1;44604 -1;33438 -1;45163 -1;41250 -1;4\
    5424 -1;36197 -1;45651 -1;42175 -1;46219 -1;41922 -1;46377 -1;46384 -1;46430 -1;42250 -1;4\
    6477 -1;46498 -1;46553 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13486 B15744.0;26207 B15744.49;31425 B15744.50;29365 B15744.51;34042 B15744.52;29782 B15744.9;\
    38959 B15744.10;35929 B15744.11;40031 B15744.12;37067 B15744.37;39451 B15744.38;39441 B15744.3\
    9;40629 B15744.68;40927 B15744.13;44343 B15744.14;44352 B15744.15;44604 B15744.16;33438 B15744\
    .53;45163 B15744.64;41250 B15744.55;45424 B15744.56;36197 B15744.25;45651 B15744.26;42175 B157\
    44.27;46219 B15744.69;41922 B15744.67;46377 B15744.66;46384 B15744.72;46430 B15744.48;42250 B1\
    5744.29;46477 B15744.30;46498 B15744.31;46553 B15744.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13484 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (48303) 8388608, degreeTerms% "13484 1;1348\
    5 -1;27008 -1;38306 -1;38313 -1;44908 -1;29838 -1;41002 -1;41019 -1;45313 -1;33400 -1;4120\
    1 -1;45137 -1;45412 -1;36178 -1;42150 -1;45638 -1;46208 -1;33438 -1;45163 -1;41250 -1;4542\
    4 -1;36197 -1;45651 -1;42175 -1;46219 -1;41922 -1;46377 -1;46384 -1;46430 -1;42250 -1;4647\
    7 -1;46498 -1;46553 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13485 B15744.0;27008 B15744.57;38306 B15744.58;38313 B15744.59;44908 B15744.60;29838 B157\
      44.17;41002 B15744.18;41019 B15744.19;45313 B15744.20;33400 B15744.41;41201 B15744.42;45\
      137 B15744.71;45412 B15744.44;36178 B15744.21;42150 B15744.22;45638 B15744.23;46208 B157\
      44.24;33438 B15744.53;45163 B15744.64;41250 B15744.55;45424 B15744.56;36197 B15744.25;45\
      651 B15744.26;42175 B15744.27;46219 B15744.69;41922 B15744.67;46377 B15744.66;46384 B157\
      44.72;46430 B15744.48;42250 B15744.29;46477 B15744.30;46498 B15744.31;46553 B15744.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15760


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13491 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-329977) 67108864, degreeTerms% "13491 1;13497 -\
    1;22961 -1;23961 -1;29146 -1;33939 -1;29356 -1;34033 -1;35917 -1;40011 -1;31426 -1;34061 -1;38\
    960 -1;40041 -1;39453 -1;40639 -1;44344 -1;44605 -1;38301 -1;44898 -1;41000 -1;45314 -1;41234 \
    -1;45418 -1;42156 -1;46212 -1;45160 -1;45426 -1;45650 -1;46217 -1;46378 -1;46431 -1;46480 -1;4\
    6554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13497 B15744.0;22961 B15744.62;23961 B15744.63;29146 B15744.2;33939 B15744.4;29356 B15744\
      .34;34033 B15744.36;35917 B15744.6;40011 B15744.8;31426 B15744.50;34061 B15744.52;38960 \
      B15744.10;40041 B15744.12;39453 B15744.38;40639 B15744.40;44344 B15744.14;44605 B15744.1\
      6;38301 B15744.58;44898 B15744.73;41000 B15744.18;45314 B15744.20;41234 B15744.42;45418 \
      B15744.44;42156 B15744.22;46212 B15744.24;45160 B15744.64;45426 B15744.65;45650 B15744.2\
      6;46217 B15744.28;46378 B15744.66;46431 B15744.48;46480 B15744.30;46554 B15744.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13491 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-262883) 33554432, degreeTerms% "13491 1;13496 -\
    1;22976 -1;23961 -1;29160 -1;33939 -1;31433 -1;34033 -1;38988 -1;40011 -1;29374 -1;34061 -1;35\
    921 -1;40041 -1;39471 -1;40639 -1;44362 -1;44605 -1;38294 -1;44898 -1;41018 -1;45314 -1;45155 \
    -1;45418 -1;45642 -1;46212 -1;41239 -1;45426 -1;42173 -1;46217 -1;46391 -1;46431 -1;46496 -1;4\
    6554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13496 B15744.0;22976 B15744.70;23961 B15744.63;29160 B15744.3;33939 B15744.4;31433 B15744\
      .35;34033 B15744.36;38988 B15744.7;40011 B15744.8;29374 B15744.51;34061 B15744.52;35921 \
      B15744.11;40041 B15744.12;39471 B15744.39;40639 B15744.40;44362 B15744.15;44605 B15744.1\
      6;38294 B15744.59;44898 B15744.73;41018 B15744.19;45314 B15744.20;45155 B15744.43;45418 \
      B15744.44;45642 B15744.23;46212 B15744.24;41239 B15744.55;45426 B15744.65;42173 B15744.2\
      7;46217 B15744.28;46391 B15744.47;46431 B15744.48;46496 B15744.31;46554 B15744.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13491 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1498159) 33554432, degreeTerms% "13491 1;13\
    495 -1;25703 -1;29146 -1;29160 -1;33939 -1;29774 -1;35917 -1;38988 -1;40011 -1;29781 -1;38\
    960 -1;35921 -1;40041 -1;40932 -1;44344 -1;44362 -1;44605 -1;29835 -1;41000 -1;41018 -1;45\
    314 -1;36180 -1;42156 -1;45642 -1;46212 -1;36194 -1;45650 -1;42173 -1;46217 -1;42247 -1;46\
    480 -1;46496 -1;46554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13495 B15744.0;25703 B15744.1;29146 B15744.2;29160 B15744.3;33939 B15744.4;29774 B15744.5;3591\
    7 B15744.6;38988 B15744.7;40011 B15744.8;29781 B15744.9;38960 B15744.10;35921 B15744.11;40041 \
    B15744.12;40932 B15744.13;44344 B15744.14;44362 B15744.15;44605 B15744.16;29835 B15744.17;4100\
    0 B15744.18;41018 B15744.19;45314 B15744.20;36180 B15744.21;42156 B15744.22;45642 B15744.23;46\
    212 B15744.24;36194 B15744.25;45650 B15744.26;42173 B15744.27;46217 B15744.28;42247 B15744.29;\
    46480 B15744.30;46496 B15744.31;46554 B15744.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13491 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1265981) 67108864, degreeTerms% "13491 1;13\
    494 -1;26200 -1;29356 -1;31433 -1;34033 -1;29774 -1;35917 -1;38988 -1;40011 -1;37088 -1;39\
    453 -1;39471 -1;40639 -1;40932 -1;44344 -1;44362 -1;44605 -1;33421 -1;41234 -1;45155 -1;45\
    418 -1;36180 -1;42156 -1;45642 -1;46212 -1;41913 -1;46378 -1;46391 -1;46431 -1;42247 -1;46\
    480 -1;46496 -1;46554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13494 B15744.0;26200 B15744.33;29356 B15744.34;31433 B15744.35;34033 B15744.36;29774 B157\
      44.5;35917 B15744.6;38988 B15744.7;40011 B15744.8;37088 B15744.37;39453 B15744.38;39471 \
      B15744.39;40639 B15744.40;40932 B15744.13;44344 B15744.14;44362 B15744.15;44605 B15744.1\
      6;33421 B15744.41;41234 B15744.42;45155 B15744.43;45418 B15744.44;36180 B15744.21;42156 \
      B15744.22;45642 B15744.23;46212 B15744.24;41913 B15744.74;46378 B15744.66;46391 B15744.4\
      7;46431 B15744.48;42247 B15744.29;46480 B15744.30;46496 B15744.31;46554 B15744.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13491 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1115175) 67108864, degreeTerms% "13491 1;13\
    493 -1;26203 -1;31426 -1;29374 -1;34061 -1;29781 -1;38960 -1;35921 -1;40041 -1;37088 -1;39\
    453 -1;39471 -1;40639 -1;40932 -1;44344 -1;44362 -1;44605 -1;33417 -1;45160 -1;41239 -1;45\
    426 -1;36194 -1;45650 -1;42173 -1;46217 -1;41913 -1;46378 -1;46391 -1;46431 -1;42247 -1;46\
    480 -1;46496 -1;46554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13493 B15744.0;26203 B15744.49;31426 B15744.50;29374 B15744.51;34061 B15744.52;29781 B15744.9;\
    38960 B15744.10;35921 B15744.11;40041 B15744.12;37088 B15744.37;39453 B15744.38;39471 B15744.3\
    9;40639 B15744.40;40932 B15744.13;44344 B15744.14;44362 B15744.15;44605 B15744.16;33417 B15744\
    .53;45160 B15744.64;41239 B15744.55;45426 B15744.65;36194 B15744.25;45650 B15744.26;42173 B157\
    44.27;46217 B15744.28;41913 B15744.74;46378 B15744.66;46391 B15744.47;46431 B15744.48;42247 B1\
    5744.29;46480 B15744.30;46496 B15744.31;46554 B15744.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13491 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (552019) 67108864, degreeTerms% "13491 1;1349\
    2 -1;26989 -1;38301 -1;38294 -1;44898 -1;29835 -1;41000 -1;41018 -1;45314 -1;33421 -1;4123\
    4 -1;45155 -1;45418 -1;36180 -1;42156 -1;45642 -1;46212 -1;33417 -1;45160 -1;41239 -1;4542\
    6 -1;36194 -1;45650 -1;42173 -1;46217 -1;41913 -1;46378 -1;46391 -1;46431 -1;42247 -1;4648\
    0 -1;46496 -1;46554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13492 B15744.0;26989 B15744.75;38301 B15744.58;38294 B15744.59;44898 B15744.73;29835 B157\
      44.17;41000 B15744.18;41018 B15744.19;45314 B15744.20;33421 B15744.41;41234 B15744.42;45\
      155 B15744.43;45418 B15744.44;36180 B15744.21;42156 B15744.22;45642 B15744.23;46212 B157\
      44.24;33417 B15744.53;45160 B15744.64;41239 B15744.55;45426 B15744.65;36194 B15744.25;45\
      650 B15744.26;42173 B15744.27;46217 B15744.28;41913 B15744.74;46378 B15744.66;46391 B157\
      44.47;46431 B15744.48;42247 B15744.29;46480 B15744.30;46496 B15744.31;46554 B15744.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13498 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1264051) 67108864, degreeTerms% "13498 1;13\
    504 -1;22962 -1;23962 -1;29142 -1;33940 -1;29352 -1;34034 -1;35912 -1;40012 -1;31427 -1;34\
    082 -1;38962 -1;40056 -1;39455 -1;40641 -1;44345 -1;44607 -1;38303 -1;44910 -1;40993 -1;45\
    317 -1;41190 -1;45411 -1;42133 -1;46203 -1;45168 -1;45449 -1;45646 -1;46241 -1;46365 -1;46\
    432 -1;46453 -1;46555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13504 B15744.0;22962 B15744.62;23962 B15744.63;29142 B15744.2;33940 B15744.4;29352 B15744\
      .34;34034 B15744.36;35912 B15744.6;40012 B15744.8;31427 B15744.50;34082 B15744.52;38962 \
      B15744.10;40056 B15744.12;39455 B15744.38;40641 B15744.40;44345 B15744.14;44607 B15744.1\
      6;38303 B15744.58;44910 B15744.60;40993 B15744.18;45317 B15744.20;41190 B15744.42;45411 \
      B15744.44;42133 B15744.22;46203 B15744.24;45168 B15744.64;45449 B15744.56;45646 B15744.2\
      6;46241 B15744.28;46365 B15744.66;46432 B15744.48;46453 B15744.30;46555 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13498 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-119511) 4194304, degreeTerms% "13498 1;1350\
    3 -1;22993 -1;23962 -1;29177 -1;33940 -1;31448 -1;34034 -1;38999 -1;40012 -1;29409 -1;3408\
    2 -1;35943 -1;40056 -1;39491 -1;40641 -1;44373 -1;44607 -1;38344 -1;44910 -1;41016 -1;4531\
    7 -1;45132 -1;45411 -1;45626 -1;46203 -1;41255 -1;45449 -1;42169 -1;46241 -1;46380 -1;4643\
    2 -1;46484 -1;46555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13503 B15744.0;22993 B15744.70;23962 B15744.63;29177 B15744.3;33940 B15744.4;31448 B15744\
      .35;34034 B15744.36;38999 B15744.7;40012 B15744.8;29409 B15744.51;34082 B15744.52;35943 \
      B15744.11;40056 B15744.12;39491 B15744.39;40641 B15744.40;44373 B15744.15;44607 B15744.1\
      6;38344 B15744.59;44910 B15744.60;41016 B15744.19;45317 B15744.20;45132 B15744.43;45411 \
      B15744.44;45626 B15744.23;46203 B15744.24;41255 B15744.55;45449 B15744.56;42169 B15744.2\
      7;46241 B15744.28;46380 B15744.47;46432 B15744.48;46484 B15744.31;46555 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13498 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1816207) 67108864, degreeTerms% "13498 1;13502 -\
    1;25697 -1;29142 -1;29177 -1;33940 -1;29755 -1;35912 -1;38999 -1;40012 -1;29776 -1;38962 -1;35\
    943 -1;40056 -1;40913 -1;44345 -1;44373 -1;44607 -1;29822 -1;40993 -1;41016 -1;45317 -1;36166 \
    -1;42133 -1;45626 -1;46203 -1;36183 -1;45646 -1;42169 -1;46241 -1;42226 -1;46453 -1;46484 -1;4\
    6555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13502 B15744.0;25697 B15744.1;29142 B15744.2;29177 B15744.3;33940 B15744.4;29755 B15744.5;3591\
    2 B15744.6;38999 B15744.7;40012 B15744.8;29776 B15744.9;38962 B15744.10;35943 B15744.11;40056 \
    B15744.12;40913 B15744.13;44345 B15744.14;44373 B15744.15;44607 B15744.16;29822 B15744.17;4099\
    3 B15744.18;41016 B15744.19;45317 B15744.20;36166 B15744.21;42133 B15744.22;45626 B15744.23;46\
    203 B15744.24;36183 B15744.25;45646 B15744.26;42169 B15744.27;46241 B15744.28;42226 B15744.29;\
    46453 B15744.30;46484 B15744.31;46555 B15744.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13498 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (349433) 33554432, degreeTerms% "13498 1;1350\
    1 -1;26165 -1;29352 -1;31448 -1;34034 -1;29755 -1;35912 -1;38999 -1;40012 -1;37075 -1;3945\
    5 -1;39491 -1;40641 -1;40913 -1;44345 -1;44373 -1;44607 -1;33381 -1;41190 -1;45132 -1;4541\
    1 -1;36166 -1;42133 -1;45626 -1;46203 -1;41916 -1;46365 -1;46380 -1;46432 -1;42226 -1;4645\
    3 -1;46484 -1;46555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13501 B15744.0;26165 B15744.33;29352 B15744.34;31448 B15744.35;34034 B15744.36;29755 B157\
      44.5;35912 B15744.6;38999 B15744.7;40012 B15744.8;37075 B15744.37;39455 B15744.38;39491 \
      B15744.39;40641 B15744.40;40913 B15744.13;44345 B15744.14;44373 B15744.15;44607 B15744.1\
      6;33381 B15744.41;41190 B15744.42;45132 B15744.43;45411 B15744.44;36166 B15744.21;42133 \
      B15744.22;45626 B15744.23;46203 B15744.24;41916 B15744.67;46365 B15744.66;46380 B15744.4\
      7;46432 B15744.48;42226 B15744.29;46453 B15744.30;46484 B15744.31;46555 B15744.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13498 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-615281) 67108864, degreeTerms% "13498 1;13\
    500 -1;26211 -1;31427 -1;29409 -1;34082 -1;29776 -1;38962 -1;35943 -1;40056 -1;37075 -1;39\
    455 -1;39491 -1;40641 -1;40913 -1;44345 -1;44373 -1;44607 -1;33435 -1;45168 -1;41255 -1;45\
    449 -1;36183 -1;45646 -1;42169 -1;46241 -1;41916 -1;46365 -1;46380 -1;46432 -1;42226 -1;46\
    453 -1;46484 -1;46555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13500 B15744.0;26211 B15744.49;31427 B15744.50;29409 B15744.51;34082 B15744.52;29776 B15744.9;\
    38962 B15744.10;35943 B15744.11;40056 B15744.12;37075 B15744.37;39455 B15744.38;39491 B15744.3\
    9;40641 B15744.40;40913 B15744.13;44345 B15744.14;44373 B15744.15;44607 B15744.16;33435 B15744\
    .53;45168 B15744.64;41255 B15744.55;45449 B15744.56;36183 B15744.25;45646 B15744.26;42169 B157\
    44.27;46241 B15744.28;41916 B15744.67;46365 B15744.66;46380 B15744.47;46432 B15744.48;42226 B1\
    5744.29;46453 B15744.30;46484 B15744.31;46555 B15744.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13498 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (11059) 1048576, degreeTerms% "13498 1;1349\
    9 -1;27000 -1;38303 -1;38344 -1;44910 -1;29822 -1;40993 -1;41016 -1;45317 -1;33381 -1;4119\
    0 -1;45132 -1;45411 -1;36166 -1;42133 -1;45626 -1;46203 -1;33435 -1;45168 -1;41255 -1;4544\
    9 -1;36183 -1;45646 -1;42169 -1;46241 -1;41916 -1;46365 -1;46380 -1;46432 -1;42226 -1;4645\
    3 -1;46484 -1;46555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13499 B15744.0;27000 B15744.57;38303 B15744.58;38344 B15744.59;44910 B15744.60;29822 B157\
      44.17;40993 B15744.18;41016 B15744.19;45317 B15744.20;33381 B15744.41;41190 B15744.42;45\
      132 B15744.43;45411 B15744.44;36166 B15744.21;42133 B15744.22;45626 B15744.23;46203 B157\
      44.24;33435 B15744.53;45168 B15744.64;41255 B15744.55;45449 B15744.56;36183 B15744.25;45\
      646 B15744.26;42169 B15744.27;46241 B15744.28;41916 B15744.67;46365 B15744.66;46380 B157\
      44.47;46432 B15744.48;42226 B15744.29;46453 B15744.30;46484 B15744.31;46555 B15744.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13505 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-24401) 4194304, degreeTerms% "13505 1;1351\
    1 -1;22963 -1;23963 -1;29143 -1;33941 -1;29357 -1;34037 -1;35914 -1;40014 -1;31421 -1;3407\
    9 -1;38961 -1;40054 -1;39457 -1;40643 -1;44346 -1;44608 -1;38305 -1;44911 -1;40995 -1;4531\
    8 -1;41233 -1;45416 -1;42148 -1;46206 -1;45135 -1;45435 -1;45627 -1;46227 -1;46373 -1;4643\
    3 -1;46473 -1;46556 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13511 B15744.0;22963 B15744.62;23963 B15744.63;29143 B15744.2;33941 B15744.4;29357 B15744\
      .34;34037 B15744.36;35914 B15744.6;40014 B15744.8;31421 B15744.50;34079 B15744.52;38961 \
      B15744.10;40054 B15744.12;39457 B15744.38;40643 B15744.40;44346 B15744.14;44608 B15744.1\
      6;38305 B15744.58;44911 B15744.60;40995 B15744.18;45318 B15744.20;41233 B15744.42;45416 \
      B15744.44;42148 B15744.22;46206 B15744.24;45135 B15744.64;45435 B15744.65;45627 B15744.2\
      6;46227 B15744.28;46373 B15744.66;46433 B15744.48;46473 B15744.30;46556 B15744.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13505 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (180025) 16777216, degreeTerms% "13505 1;13510 -\
    1;22992 -1;23963 -1;29176 -1;33941 -1;31466 -1;34037 -1;39000 -1;40014 -1;29395 -1;34079 -1;35\
    937 -1;40054 -1;39489 -1;40643 -1;44372 -1;44608 -1;38339 -1;44911 -1;41005 -1;45318 -1;45154 \
    -1;45416 -1;45637 -1;46206 -1;41194 -1;45435 -1;42135 -1;46227 -1;46367 -1;46433 -1;46455 -1;4\
    6556 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13510 B15744.0;22992 B15744.70;23963 B15744.63;29176 B15744.3;33941 B15744.4;31466 B15744\
      .35;34037 B15744.36;39000 B15744.7;40014 B15744.8;29395 B15744.51;34079 B15744.52;35937 \
      B15744.11;40054 B15744.12;39489 B15744.39;40643 B15744.40;44372 B15744.15;44608 B15744.1\
      6;38339 B15744.59;44911 B15744.60;41005 B15744.19;45318 B15744.20;45154 B15744.43;45416 \
      B15744.44;45637 B15744.23;46206 B15744.24;41194 B15744.55;45435 B15744.65;42135 B15744.2\
      7;46227 B15744.28;46367 B15744.47;46433 B15744.48;46455 B15744.31;46556 B15744.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13505 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (483215) 67108864, degreeTerms% "13505 1;13509 -\
    1;25698 -1;29143 -1;29176 -1;33941 -1;29767 -1;35914 -1;39000 -1;40014 -1;29756 -1;38961 -1;35\
    937 -1;40054 -1;40914 -1;44346 -1;44372 -1;44608 -1;29823 -1;40995 -1;41005 -1;45318 -1;36175 \
    -1;42148 -1;45637 -1;46206 -1;36168 -1;45627 -1;42135 -1;46227 -1;42227 -1;46473 -1;46455 -1;4\
    6556 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13509 B15744.0;25698 B15744.1;29143 B15744.2;29176 B15744.3;33941 B15744.4;29767 B15744.5;3591\
    4 B15744.6;39000 B15744.7;40014 B15744.8;29756 B15744.9;38961 B15744.10;35937 B15744.11;40054 \
    B15744.12;40914 B15744.76;44346 B15744.14;44372 B15744.15;44608 B15744.16;29823 B15744.77;4099\
    5 B15744.18;41005 B15744.19;45318 B15744.20;36175 B15744.21;42148 B15744.22;45637 B15744.23;46\
    206 B15744.24;36168 B15744.25;45627 B15744.26;42135 B15744.27;46227 B15744.28;42227 B15744.78;\
    46473 B15744.30;46455 B15744.31;46556 B15744.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13505 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (573775) 67108864, degreeTerms% "13505 1;13508 -\
    1;26199 -1;29357 -1;31466 -1;34037 -1;29767 -1;35914 -1;39000 -1;40014 -1;37077 -1;39457 -1;39\
    489 -1;40643 -1;40914 -1;44346 -1;44372 -1;44608 -1;33431 -1;41233 -1;45154 -1;45416 -1;36175 \
    -1;42148 -1;45637 -1;46206 -1;41917 -1;46373 -1;46367 -1;46433 -1;42227 -1;46473 -1;46455 -1;4\
    6556 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13508 B15744.0;26199 B15744.33;29357 B15744.34;31466 B15744.35;34037 B15744.36;29767 B157\
      44.5;35914 B15744.6;39000 B15744.7;40014 B15744.8;37077 B15744.79;39457 B15744.38;39489 \
      B15744.39;40643 B15744.40;40914 B15744.76;44346 B15744.14;44372 B15744.15;44608 B15744.1\
      6;33431 B15744.41;41233 B15744.42;45154 B15744.43;45416 B15744.44;36175 B15744.21;42148 \
      B15744.22;45637 B15744.23;46206 B15744.24;41917 B15744.80;46373 B15744.66;46367 B15744.4\
      7;46433 B15744.48;42227 B15744.78;46473 B15744.30;46455 B15744.31;46556 B15744.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15776


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13505 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (67447) 67108864, degreeTerms% "13505 1;1350\
    7 -1;26168 -1;31421 -1;29395 -1;34079 -1;29756 -1;38961 -1;35937 -1;40054 -1;37077 -1;3945\
    7 -1;39489 -1;40643 -1;40914 -1;44346 -1;44372 -1;44608 -1;33383 -1;45135 -1;41194 -1;4543\
    5 -1;36168 -1;45627 -1;42135 -1;46227 -1;41917 -1;46373 -1;46367 -1;46433 -1;42227 -1;4647\
    3 -1;46455 -1;46556 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13507 B15744.0;26168 B15744.49;31421 B15744.50;29395 B15744.51;34079 B15744.52;29756 B15744.9;\
    38961 B15744.10;35937 B15744.11;40054 B15744.12;37077 B15744.79;39457 B15744.38;39489 B15744.3\
    9;40643 B15744.40;40914 B15744.76;44346 B15744.14;44372 B15744.15;44608 B15744.16;33383 B15744\
    .53;45135 B15744.64;41194 B15744.55;45435 B15744.65;36168 B15744.25;45627 B15744.26;42135 B157\
    44.27;46227 B15744.28;41917 B15744.80;46373 B15744.66;46367 B15744.47;46433 B15744.48;42227 B1\
    5744.78;46473 B15744.30;46455 B15744.31;46556 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13505 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (349175) 33554432, degreeTerms% "13505 1;1350\
    6 -1;27001 -1;38305 -1;38339 -1;44911 -1;29823 -1;40995 -1;41005 -1;45318 -1;33431 -1;4123\
    3 -1;45154 -1;45416 -1;36175 -1;42148 -1;45637 -1;46206 -1;33383 -1;45135 -1;41194 -1;4543\
    5 -1;36168 -1;45627 -1;42135 -1;46227 -1;41917 -1;46373 -1;46367 -1;46433 -1;42227 -1;4647\
    3 -1;46455 -1;46556 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13506 B15744.0;27001 B15744.75;38305 B15744.58;38339 B15744.59;44911 B15744.60;29823 B157\
      44.77;40995 B15744.18;41005 B15744.19;45318 B15744.20;33431 B15744.41;41233 B15744.42;45\
      154 B15744.43;45416 B15744.44;36175 B15744.21;42148 B15744.22;45637 B15744.23;46206 B157\
      44.24;33383 B15744.53;45135 B15744.64;41194 B15744.55;45435 B15744.65;36168 B15744.25;45\
      627 B15744.26;42135 B15744.27;46227 B15744.28;41917 B15744.80;46373 B15744.66;46367 B157\
      44.47;46433 B15744.48;42227 B15744.78;46473 B15744.30;46455 B15744.31;46556 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13512 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1388365) 67108864, degreeTerms% "13512 1;13\
    518 -1;22964 -1;23964 -1;29147 -1;33943 -1;29353 -1;34035 -1;35916 -1;40016 -1;31422 -1;34\
    080 -1;38964 -1;40058 -1;39454 -1;40640 -1;44347 -1;44611 -1;38307 -1;44912 -1;41003 -1;45\
    319 -1;41220 -1;45414 -1;42151 -1;46209 -1;45145 -1;45448 -1;45649 -1;46244 -1;46376 -1;46\
    434 -1;46476 -1;46557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13518 B15744.0;22964 B15744.62;23964 B15744.63;29147 B15744.2;33943 B15744.4;29353 B15744\
      .34;34035 B15744.36;35916 B15744.6;40016 B15744.8;31422 B15744.50;34080 B15744.52;38964 \
      B15744.10;40058 B15744.12;39454 B15744.38;40640 B15744.40;44347 B15744.14;44611 B15744.1\
      6;38307 B15744.58;44912 B15744.60;41003 B15744.18;45319 B15744.20;41220 B15744.42;45414 \
      B15744.44;42151 B15744.22;46209 B15744.24;45145 B15744.54;45448 B15744.56;45649 B15744.2\
      6;46244 B15744.28;46376 B15744.66;46434 B15744.48;46476 B15744.30;46557 B15744.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13512 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1305257) 33554432, degreeTerms% "13512 1;13\
    517 -1;22994 -1;23964 -1;29181 -1;33943 -1;31454 -1;34035 -1;39002 -1;40016 -1;29400 -1;34\
    080 -1;35945 -1;40058 -1;39488 -1;40640 -1;44374 -1;44611 -1;38346 -1;44912 -1;41024 -1;45\
    319 -1;45147 -1;45414 -1;45639 -1;46209 -1;41224 -1;45448 -1;42172 -1;46244 -1;46382 -1;46\
    434 -1;46493 -1;46557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13517 B15744.0;22994 B15744.70;23964 B15744.63;29181 B15744.3;33943 B15744.4;31454 B15744\
      .35;34035 B15744.36;39002 B15744.7;40016 B15744.8;29400 B15744.51;34080 B15744.52;35945 \
      B15744.11;40058 B15744.12;39488 B15744.39;40640 B15744.40;44374 B15744.15;44611 B15744.1\
      6;38346 B15744.59;44912 B15744.60;41024 B15744.19;45319 B15744.20;45147 B15744.71;45414 \
      B15744.44;45639 B15744.23;46209 B15744.24;41224 B15744.55;45448 B15744.56;42172 B15744.2\
      7;46244 B15744.28;46382 B15744.81;46434 B15744.48;46493 B15744.31;46557 B15744.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13512 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-916373) 8388608, degreeTerms% "13512 1;1351\
    6 -1;25704 -1;29147 -1;29181 -1;33943 -1;29770 -1;35916 -1;39002 -1;40016 -1;29779 -1;3896\
    4 -1;35945 -1;40058 -1;40926 -1;44347 -1;44374 -1;44611 -1;29837 -1;41003 -1;41024 -1;4531\
    9 -1;36177 -1;42151 -1;45639 -1;46209 -1;36191 -1;45649 -1;42172 -1;46244 -1;42248 -1;4647\
    6 -1;46493 -1;46557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13516 B15744.0;25704 B15744.1;29147 B15744.2;29181 B15744.3;33943 B15744.4;29770 B15744.5;3591\
    6 B15744.6;39002 B15744.7;40016 B15744.8;29779 B15744.9;38964 B15744.10;35945 B15744.11;40058 \
    B15744.12;40926 B15744.13;44347 B15744.14;44374 B15744.15;44611 B15744.16;29837 B15744.17;4100\
    3 B15744.18;41024 B15744.19;45319 B15744.20;36177 B15744.21;42151 B15744.22;45639 B15744.23;46\
    209 B15744.24;36191 B15744.25;45649 B15744.26;42172 B15744.27;46244 B15744.28;42248 B15744.29;\
    46476 B15744.30;46493 B15744.31;46557 B15744.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13512 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2466307) 67108864, degreeTerms% "13512 1;13\
    515 -1;26182 -1;29353 -1;31454 -1;34035 -1;29770 -1;35916 -1;39002 -1;40016 -1;37059 -1;39\
    454 -1;39488 -1;40640 -1;40926 -1;44347 -1;44374 -1;44611 -1;33391 -1;41220 -1;45147 -1;45\
    414 -1;36177 -1;42151 -1;45639 -1;46209 -1;41918 -1;46376 -1;46382 -1;46434 -1;42248 -1;46\
    476 -1;46493 -1;46557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13515 B15744.0;26182 B15744.33;29353 B15744.34;31454 B15744.35;34035 B15744.36;29770 B157\
      44.5;35916 B15744.6;39002 B15744.7;40016 B15744.8;37059 B15744.37;39454 B15744.38;39488 \
      B15744.39;40640 B15744.40;40926 B15744.13;44347 B15744.14;44374 B15744.15;44611 B15744.1\
      6;33391 B15744.41;41220 B15744.42;45147 B15744.71;45414 B15744.44;36177 B15744.21;42151 \
      B15744.22;45639 B15744.23;46209 B15744.24;41918 B15744.82;46376 B15744.66;46382 B15744.8\
      1;46434 B15744.48;42248 B15744.29;46476 B15744.30;46493 B15744.31;46557 B15744.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13512 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-459987) 8388608, degreeTerms% "13512 1;1351\
    4 -1;26185 -1;31422 -1;29400 -1;34080 -1;29779 -1;38964 -1;35945 -1;40058 -1;37059 -1;3945\
    4 -1;39488 -1;40640 -1;40926 -1;44347 -1;44374 -1;44611 -1;33393 -1;45145 -1;41224 -1;4544\
    8 -1;36191 -1;45649 -1;42172 -1;46244 -1;41918 -1;46376 -1;46382 -1;46434 -1;42248 -1;4647\
    6 -1;46493 -1;46557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13514 B15744.0;26185 B15744.49;31422 B15744.50;29400 B15744.51;34080 B15744.52;29779 B15744.9;\
    38964 B15744.10;35945 B15744.11;40058 B15744.12;37059 B15744.37;39454 B15744.38;39488 B15744.3\
    9;40640 B15744.40;40926 B15744.13;44347 B15744.14;44374 B15744.15;44611 B15744.16;33393 B15744\
    .53;45145 B15744.54;41224 B15744.55;45448 B15744.56;36191 B15744.25;45649 B15744.26;42172 B157\
    44.27;46244 B15744.28;41918 B15744.82;46376 B15744.66;46382 B15744.81;46434 B15744.48;42248 B1\
    5744.29;46476 B15744.30;46493 B15744.31;46557 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13512 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-516785) 67108864, degreeTerms% "13512 1;13513 -\
    1;27007 -1;38307 -1;38346 -1;44912 -1;29837 -1;41003 -1;41024 -1;45319 -1;33391 -1;41220 -1;45\
    147 -1;45414 -1;36177 -1;42151 -1;45639 -1;46209 -1;33393 -1;45145 -1;41224 -1;45448 -1;36191 \
    -1;45649 -1;42172 -1;46244 -1;41918 -1;46376 -1;46382 -1;46434 -1;42248 -1;46476 -1;46493 -1;4\
    6557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13513 B15744.0;27007 B15744.57;38307 B15744.58;38346 B15744.59;44912 B15744.60;29837 B157\
      44.17;41003 B15744.18;41024 B15744.19;45319 B15744.20;33391 B15744.41;41220 B15744.42;45\
      147 B15744.71;45414 B15744.44;36177 B15744.21;42151 B15744.22;45639 B15744.23;46209 B157\
      44.24;33393 B15744.53;45145 B15744.54;41224 B15744.55;45448 B15744.56;36191 B15744.25;45\
      649 B15744.26;42172 B15744.27;46244 B15744.28;41918 B15744.82;46376 B15744.66;46382 B157\
      44.81;46434 B15744.48;42248 B15744.29;46476 B15744.30;46493 B15744.31;46557 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13519 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1015589) 67108864, degreeTerms% "13519 1;13\
    525 -1;22965 -1;23965 -1;29148 -1;33944 -1;29358 -1;34038 -1;35926 -1;40029 -1;31407 -1;34\
    068 -1;38966 -1;40059 -1;39436 -1;40625 -1;44349 -1;44612 -1;38308 -1;44913 -1;41049 -1;45\
    320 -1;41249 -1;45420 -1;42217 -1;46213 -1;45128 -1;45440 -1;45662 -1;46252 -1;46379 -1;46\
    435 -1;46499 -1;46558 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13525 B15744.0;22965 B15744.62;23965 B15744.63;29148 B15744.2;33944 B15744.4;29358 B15744\
      .34;34038 B15744.36;35926 B15744.6;40029 B15744.8;31407 B15744.50;34068 B15744.52;38966 \
      B15744.10;40059 B15744.12;39436 B15744.38;40625 B15744.40;44349 B15744.14;44612 B15744.1\
      6;38308 B15744.58;44913 B15744.60;41049 B15744.18;45320 B15744.20;41249 B15744.42;45420 \
      B15744.83;42217 B15744.22;46213 B15744.84;45128 B15744.54;45440 B15744.56;45662 B15744.2\
      6;46252 B15744.28;46379 B15744.46;46435 B15744.48;46499 B15744.85;46558 B15744.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13519 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-80213) 33554432, degreeTerms% "13519 1;1352\
    4 -1;22995 -1;23965 -1;29197 -1;33944 -1;31467 -1;34038 -1;39004 -1;40029 -1;29385 -1;3406\
    8 -1;35953 -1;40059 -1;39478 -1;40625 -1;44376 -1;44612 -1;38350 -1;44913 -1;41067 -1;4532\
    0 -1;45162 -1;45420 -1;45679 -1;46213 -1;41198 -1;45440 -1;42195 -1;46252 -1;46388 -1;4643\
    5 -1;46504 -1;46558 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13524 B15744.0;22995 B15744.70;23965 B15744.63;29197 B15744.3;33944 B15744.4;31467 B15744\
      .35;34038 B15744.36;39004 B15744.7;40029 B15744.8;29385 B15744.51;34068 B15744.52;35953 \
      B15744.11;40059 B15744.12;39478 B15744.39;40625 B15744.40;44376 B15744.15;44612 B15744.1\
      6;38350 B15744.59;44913 B15744.60;41067 B15744.19;45320 B15744.20;45162 B15744.43;45420 \
      B15744.83;45679 B15744.23;46213 B15744.84;41198 B15744.55;45440 B15744.56;42195 B15744.2\
      7;46252 B15744.28;46388 B15744.81;46435 B15744.48;46504 B15744.31;46558 B15744.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13519 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-279175) 67108864, degreeTerms% "13519 1;13\
    523 -1;25717 -1;29148 -1;29197 -1;33944 -1;29817 -1;35926 -1;39004 -1;40029 -1;29799 -1;38\
    966 -1;35953 -1;40059 -1;40942 -1;44349 -1;44376 -1;44612 -1;29856 -1;41049 -1;41067 -1;45\
    320 -1;36215 -1;42217 -1;45679 -1;46213 -1;36203 -1;45662 -1;42195 -1;46252 -1;42272 -1;46\
    499 -1;46504 -1;46558 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13523 B15744.0;25717 B15744.1;29148 B15744.2;29197 B15744.3;33944 B15744.4;29817 B15744.5;3592\
    6 B15744.6;39004 B15744.7;40029 B15744.8;29799 B15744.9;38966 B15744.10;35953 B15744.11;40059 \
    B15744.12;40942 B15744.76;44349 B15744.14;44376 B15744.15;44612 B15744.16;29856 B15744.77;4104\
    9 B15744.18;41067 B15744.19;45320 B15744.20;36215 B15744.21;42217 B15744.22;45679 B15744.23;46\
    213 B15744.84;36203 B15744.25;45662 B15744.26;42195 B15744.27;46252 B15744.28;42272 B15744.78;\
    46499 B15744.85;46504 B15744.31;46558 B15744.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13519 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-294381) 33554432, degreeTerms% "13519 1;13\
    522 -1;26206 -1;29358 -1;31467 -1;34038 -1;29817 -1;35926 -1;39004 -1;40029 -1;37061 -1;39\
    436 -1;39478 -1;40625 -1;40942 -1;44349 -1;44376 -1;44612 -1;33439 -1;41249 -1;45162 -1;45\
    420 -1;36215 -1;42217 -1;45679 -1;46213 -1;41919 -1;46379 -1;46388 -1;46435 -1;42272 -1;46\
    499 -1;46504 -1;46558 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13522 B15744.0;26206 B15744.33;29358 B15744.34;31467 B15744.35;34038 B15744.36;29817 B157\
      44.5;35926 B15744.6;39004 B15744.7;40029 B15744.8;37061 B15744.79;39436 B15744.38;39478 \
      B15744.39;40625 B15744.40;40942 B15744.76;44349 B15744.14;44376 B15744.15;44612 B15744.1\
      6;33439 B15744.41;41249 B15744.42;45162 B15744.43;45420 B15744.83;36215 B15744.21;42217 \
      B15744.22;45679 B15744.23;46213 B15744.84;41919 B15744.86;46379 B15744.46;46388 B15744.8\
      1;46435 B15744.48;42272 B15744.78;46499 B15744.85;46504 B15744.31;46558 B15744.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13519 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-219823) 16777216, degreeTerms% "13519 1;13\
    521 -1;26171 -1;31407 -1;29385 -1;34068 -1;29799 -1;38966 -1;35953 -1;40059 -1;37061 -1;39\
    436 -1;39478 -1;40625 -1;40942 -1;44349 -1;44376 -1;44612 -1;33395 -1;45128 -1;41198 -1;45\
    440 -1;36203 -1;45662 -1;42195 -1;46252 -1;41919 -1;46379 -1;46388 -1;46435 -1;42272 -1;46\
    499 -1;46504 -1;46558 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13521 B15744.0;26171 B15744.49;31407 B15744.50;29385 B15744.51;34068 B15744.52;29799 B15744.9;\
    38966 B15744.10;35953 B15744.11;40059 B15744.12;37061 B15744.79;39436 B15744.38;39478 B15744.3\
    9;40625 B15744.40;40942 B15744.76;44349 B15744.14;44376 B15744.15;44612 B15744.16;33395 B15744\
    .53;45128 B15744.54;41198 B15744.55;45440 B15744.56;36203 B15744.25;45662 B15744.26;42195 B157\
    44.27;46252 B15744.28;41919 B15744.86;46379 B15744.46;46388 B15744.81;46435 B15744.48;42272 B1\
    5744.78;46499 B15744.85;46504 B15744.31;46558 B15744.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13519 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-347603) 33554432, degreeTerms% "13519 1;13\
    520 -1;27012 -1;38308 -1;38350 -1;44913 -1;29856 -1;41049 -1;41067 -1;45320 -1;33439 -1;41\
    249 -1;45162 -1;45420 -1;36215 -1;42217 -1;45679 -1;46213 -1;33395 -1;45128 -1;41198 -1;45\
    440 -1;36203 -1;45662 -1;42195 -1;46252 -1;41919 -1;46379 -1;46388 -1;46435 -1;42272 -1;46\
    499 -1;46504 -1;46558 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13520 B15744.0;27012 B15744.75;38308 B15744.58;38350 B15744.59;44913 B15744.60;29856 B157\
      44.77;41049 B15744.18;41067 B15744.19;45320 B15744.20;33439 B15744.41;41249 B15744.42;45\
      162 B15744.43;45420 B15744.83;36215 B15744.21;42217 B15744.22;45679 B15744.23;46213 B157\
      44.84;33395 B15744.53;45128 B15744.54;41198 B15744.55;45440 B15744.56;36203 B15744.25;45\
      662 B15744.26;42195 B15744.27;46252 B15744.28;41919 B15744.86;46379 B15744.46;46388 B157\
      44.81;46435 B15744.48;42272 B15744.78;46499 B15744.85;46504 B15744.31;46558 B15744.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13526 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3294419) 67108864, degreeTerms% "13526 1;1\
    3532 -1;22966 -1;23966 -1;29149 -1;33946 -1;29359 -1;34040 -1;35919 -1;40030 -1;31409 -1;3\
    4071 -1;38968 -1;40061 -1;39439 -1;40627 -1;44351 -1;44613 -1;38289 -1;44895 -1;41043 -1;4\
    5321 -1;41238 -1;45421 -1;42210 -1;46214 -1;45132 -1;45442 -1;45667 -1;46253 -1;46380 -1;4\
    6436 -1;46500 -1;46559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13532 B15744.0;22966 B15744.62;23966 B15744.63;29149 B15744.2;33946 B15744.4;29359 B15744\
      .34;34040 B15744.36;35919 B15744.6;40030 B15744.8;31409 B15744.50;34071 B15744.52;38968 \
      B15744.10;40061 B15744.12;39439 B15744.38;40627 B15744.40;44351 B15744.14;44613 B15744.1\
      6;38289 B15744.58;44895 B15744.60;41043 B15744.18;45321 B15744.20;41238 B15744.42;45421 \
      B15744.83;42210 B15744.22;46214 B15744.24;45132 B15744.54;45442 B15744.56;45667 B15744.2\
      6;46253 B15744.69;46380 B15744.46;46436 B15744.48;46500 B15744.85;46559 B15744.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13526 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-81953) 2097152, degreeTerms% "13526 1;1353\
    1 -1;22996 -1;23966 -1;29198 -1;33946 -1;31468 -1;34040 -1;39005 -1;40030 -1;29390 -1;3407\
    1 -1;35955 -1;40061 -1;39480 -1;40627 -1;44377 -1;44613 -1;38330 -1;44895 -1;41062 -1;4532\
    1 -1;45159 -1;45421 -1;45676 -1;46214 -1;41207 -1;45442 -1;42201 -1;46253 -1;46392 -1;4643\
    6 -1;46506 -1;46559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13531 B15744.0;22996 B15744.70;23966 B15744.63;29198 B15744.3;33946 B15744.4;31468 B15744\
      .35;34040 B15744.36;39005 B15744.7;40030 B15744.8;29390 B15744.51;34071 B15744.52;35955 \
      B15744.11;40061 B15744.12;39480 B15744.39;40627 B15744.40;44377 B15744.15;44613 B15744.1\
      6;38330 B15744.59;44895 B15744.60;41062 B15744.19;45321 B15744.20;45159 B15744.43;45421 \
      B15744.83;45676 B15744.23;46214 B15744.24;41207 B15744.55;45442 B15744.56;42201 B15744.2\
      7;46253 B15744.69;46392 B15744.81;46436 B15744.48;46506 B15744.31;46559 B15744.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15776
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15792


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13526 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2758021) 33554432, degreeTerms% "13526 1;13\
    530 -1;25718 -1;29149 -1;29198 -1;33946 -1;29815 -1;35919 -1;39005 -1;40030 -1;29804 -1;38\
    968 -1;35955 -1;40061 -1;40947 -1;44351 -1;44377 -1;44613 -1;29850 -1;41043 -1;41062 -1;45\
    321 -1;36211 -1;42210 -1;45676 -1;46214 -1;36206 -1;45667 -1;42201 -1;46253 -1;42264 -1;46\
    500 -1;46506 -1;46559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13530 B15744.0;25718 B15744.1;29149 B15744.2;29198 B15744.3;33946 B15744.4;29815 B15744.5;3591\
    9 B15744.6;39005 B15744.7;40030 B15744.8;29804 B15744.9;38968 B15744.10;35955 B15744.11;40061 \
    B15744.12;40947 B15744.76;44351 B15744.14;44377 B15744.15;44613 B15744.16;29850 B15744.17;4104\
    3 B15744.18;41062 B15744.19;45321 B15744.20;36211 B15744.21;42210 B15744.22;45676 B15744.23;46\
    214 B15744.24;36206 B15744.25;45667 B15744.26;42201 B15744.27;46253 B15744.69;42264 B15744.29;\
    46500 B15744.85;46506 B15744.31;46559 B15744.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13526 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1642817) 33554432, degreeTerms% "13526 1;13\
    529 -1;26202 -1;29359 -1;31468 -1;34040 -1;29815 -1;35919 -1;39005 -1;40030 -1;37070 -1;39\
    439 -1;39480 -1;40627 -1;40947 -1;44351 -1;44377 -1;44613 -1;33418 -1;41238 -1;45159 -1;45\
    421 -1;36211 -1;42210 -1;45676 -1;46214 -1;41912 -1;46380 -1;46392 -1;46436 -1;42264 -1;46\
    500 -1;46506 -1;46559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13529 B15744.0;26202 B15744.33;29359 B15744.34;31468 B15744.35;34040 B15744.36;29815 B157\
      44.5;35919 B15744.6;39005 B15744.7;40030 B15744.8;37070 B15744.79;39439 B15744.38;39480 \
      B15744.39;40627 B15744.40;40947 B15744.76;44351 B15744.14;44377 B15744.15;44613 B15744.1\
      6;33418 B15744.41;41238 B15744.42;45159 B15744.43;45421 B15744.83;36211 B15744.21;42210 \
      B15744.22;45676 B15744.23;46214 B15744.24;41912 B15744.82;46380 B15744.46;46392 B15744.8\
      1;46436 B15744.48;42264 B15744.29;46500 B15744.85;46506 B15744.31;46559 B15744.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13526 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1761025) 67108864, degreeTerms% "13526 1;13\
    528 -1;26179 -1;31409 -1;29390 -1;34071 -1;29804 -1;38968 -1;35955 -1;40061 -1;37070 -1;39\
    439 -1;39480 -1;40627 -1;40947 -1;44351 -1;44377 -1;44613 -1;33398 -1;45132 -1;41207 -1;45\
    442 -1;36206 -1;45667 -1;42201 -1;46253 -1;41912 -1;46380 -1;46392 -1;46436 -1;42264 -1;46\
    500 -1;46506 -1;46559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13528 B15744.0;26179 B15744.49;31409 B15744.50;29390 B15744.51;34071 B15744.52;29804 B15744.9;\
    38968 B15744.10;35955 B15744.11;40061 B15744.12;37070 B15744.79;39439 B15744.38;39480 B15744.3\
    9;40627 B15744.40;40947 B15744.76;44351 B15744.14;44377 B15744.15;44613 B15744.16;33398 B15744\
    .53;45132 B15744.54;41207 B15744.55;45442 B15744.56;36206 B15744.25;45667 B15744.26;42201 B157\
    44.27;46253 B15744.69;41912 B15744.82;46380 B15744.46;46392 B15744.81;46436 B15744.48;42264 B1\
    5744.29;46500 B15744.85;46506 B15744.31;46559 B15744.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13526 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (966967) 67108864, degreeTerms% "13526 1;1352\
    7 -1;26992 -1;38289 -1;38330 -1;44895 -1;29850 -1;41043 -1;41062 -1;45321 -1;33418 -1;4123\
    8 -1;45159 -1;45421 -1;36211 -1;42210 -1;45676 -1;46214 -1;33398 -1;45132 -1;41207 -1;4544\
    2 -1;36206 -1;45667 -1;42201 -1;46253 -1;41912 -1;46380 -1;46392 -1;46436 -1;42264 -1;4650\
    0 -1;46506 -1;46559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13527 B15744.0;26992 B15744.57;38289 B15744.58;38330 B15744.59;44895 B15744.60;29850 B157\
      44.17;41043 B15744.18;41062 B15744.19;45321 B15744.20;33418 B15744.41;41238 B15744.42;45\
      159 B15744.43;45421 B15744.83;36211 B15744.21;42210 B15744.22;45676 B15744.23;46214 B157\
      44.24;33398 B15744.53;45132 B15744.54;41207 B15744.55;45442 B15744.56;36206 B15744.25;45\
      667 B15744.26;42201 B15744.27;46253 B15744.69;41912 B15744.82;46380 B15744.46;46392 B157\
      44.81;46436 B15744.48;42264 B15744.29;46500 B15744.85;46506 B15744.31;46559 B15744.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13533 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-389895) 16777216, degreeTerms% "13533 1;13537 -\
    1;22969 -1;23967 -1;29155 -1;33947 -1;29361 -1;34041 -2;35932 -1;40032 -2;31415 -1;38970 -1;39\
    440 -1;40628 -1;44353 -1;44614 -1;38315 -1;44914 -1;41053 -1;45322 -1;41204 -1;45423 -2;42199 \
    -1;46220 -2;45139 -1;45666 -1;46383 -1;46437 -1;46501 -1;46560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13537 B15744.61;22969 B15744.62;23967 B15744.63;29155 B15744.2;33947 B15744.4;29361 B15744.34;\
    34041 B15744.36;35932 B15744.6;40032 B15744.8;31415 B15744.50;34041 B15744.52;38970 B15744.10;\
    40032 B15744.12;39440 B15744.38;40628 B15744.40;44353 B15744.14;44614 B15744.16;38315 B15744.5\
    8;44914 B15744.60;41053 B15744.18;45322 B15744.20;41204 B15744.42;45423 B15744.83;42199 B15744\
    .22;46220 B15744.84;45139 B15744.54;45423 B15744.56;45666 B15744.26;46220 B15744.69;46383 B157\
    44.46;46437 B15744.48;46501 B15744.85;46560 B15744.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13533 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-389895) 16777216, degreeTerms% "13533 1;13537 -\
    1;22969 -1;23967 -1;29155 -1;33947 -1;31415 -1;34041 -2;38970 -1;40032 -2;29361 -1;35932 -1;39\
    440 -1;40628 -1;44353 -1;44614 -1;38315 -1;44914 -1;41053 -1;45322 -1;45139 -1;45423 -2;45666 \
    -1;46220 -2;41204 -1;42199 -1;46383 -1;46437 -1;46501 -1;46560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13537 B15744.61;22969 B15744.62;23967 B15744.63;29155 B15744.2;33947 B15744.4;29361 B15744.34;\
    34041 B15744.36;35932 B15744.6;40032 B15744.8;31415 B15744.50;34041 B15744.52;38970 B15744.10;\
    40032 B15744.12;39440 B15744.38;40628 B15744.40;44353 B15744.14;44614 B15744.16;38315 B15744.5\
    8;44914 B15744.60;41053 B15744.18;45322 B15744.20;41204 B15744.42;45423 B15744.83;42199 B15744\
    .22;46220 B15744.84;45139 B15744.54;45423 B15744.56;45666 B15744.26;46220 B15744.69;46383 B157\
    44.46;46437 B15744.48;46501 B15744.85;46560 B15744.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13533 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-696555) 33554432, degreeTerms% "13533 1;13536 -\
    1;25719 -1;29155 -2;33947 -1;29803 -2;35932 -2;38970 -2;40032 -2;40944 -1;44353 -2;44614 -1;29\
    857 -1;41053 -2;45322 -1;36208 -2;42199 -2;45666 -2;46220 -2;42273 -1;46501 -2;46560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13536 B15744.0;25719 B15744.1;29155 B15744.2;29155 B15744.3;33947 B15744.4;29803 B15744.5;3593\
    2 B15744.6;38970 B15744.7;40032 B15744.8;29803 B15744.9;38970 B15744.10;35932 B15744.11;40032 \
    B15744.12;40944 B15744.13;44353 B15744.14;44353 B15744.15;44614 B15744.16;29857 B15744.17;4105\
    3 B15744.18;41053 B15744.19;45322 B15744.20;36208 B15744.21;42199 B15744.22;45666 B15744.23;46\
    220 B15744.84;36208 B15744.25;45666 B15744.26;42199 B15744.27;46220 B15744.69;42273 B15744.29;\
    46501 B15744.85;46501 B15744.87;46560 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13533 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2294465) 67108864, degreeTerms% "13533 1;13535 \
    -1;26176 -1;29361 -1;31415 -1;34041 -1;29803 -1;35932 -1;38970 -1;40032 -1;37064 -1;39440 -2;4\
    0628 -1;40944 -1;44353 -2;44614 -1;33403 -1;41204 -1;45139 -1;45423 -1;36208 -1;42199 -1;4566\
    6 -1;46220 -1;41921 -1;46383 -2;46437 -1;42273 -1;46501 -2;46560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13535 B15744.61;26176 B15744.33;29361 B15744.34;31415 B15744.35;34041 B15744.36;29803 B15\
      744.5;35932 B15744.6;38970 B15744.7;40032 B15744.8;37064 B15744.37;39440 B15744.38;3944\
      0 B15744.39;40628 B15744.40;40944 B15744.13;44353 B15744.14;44353 B15744.15;44614 B15744\
      .16;33403 B15744.41;41204 B15744.42;45139 B15744.71;45423 B15744.83;36208 B15744.21;4219\
      9 B15744.22;45666 B15744.23;46220 B15744.84;41921 B15744.86;46383 B15744.46;46383 B15744\
      .72;46437 B15744.48;42273 B15744.29;46501 B15744.85;46501 B15744.87;46560 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13533 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2294465) 67108864, degreeTerms% "13533 1;13535 \
    -1;26176 -1;31415 -1;29361 -1;34041 -1;29803 -1;38970 -1;35932 -1;40032 -1;37064 -1;39440 -2;4\
    0628 -1;40944 -1;44353 -2;44614 -1;33403 -1;45139 -1;41204 -1;45423 -1;36208 -1;45666 -1;4219\
    9 -1;46220 -1;41921 -1;46383 -2;46437 -1;42273 -1;46501 -2;46560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13535 B15744.61;26176 B15744.33;29361 B15744.34;31415 B15744.35;34041 B15744.36;29803 B15\
      744.5;35932 B15744.6;38970 B15744.7;40032 B15744.8;37064 B15744.37;39440 B15744.38;3944\
      0 B15744.39;40628 B15744.40;40944 B15744.13;44353 B15744.14;44353 B15744.15;44614 B15744\
      .16;33403 B15744.41;41204 B15744.42;45139 B15744.71;45423 B15744.83;36208 B15744.21;4219\
      9 B15744.22;45666 B15744.23;46220 B15744.84;41921 B15744.86;46383 B15744.46;46383 B15744\
      .72;46437 B15744.48;42273 B15744.29;46501 B15744.85;46501 B15744.87;46560 B15744.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13533 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1037035) 33554432, degreeTerms% "13533 1;13534 \
    -1;27013 -1;38315 -2;44914 -1;29857 -1;41053 -2;45322 -1;33403 -2;41204 -2;45139 -2;45423 -2;3\
    6208 -2;42199 -2;45666 -2;46220 -2;41921 -1;46383 -2;46437 -1;42273 -1;46501 -2;46560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13534 B15744.0;27013 B15744.57;38315 B15744.58;38315 B15744.59;44914 B15744.60;29857 B157\
      44.17;41053 B15744.18;41053 B15744.19;45322 B15744.20;33403 B15744.41;41204 B15744.42;45\
      139 B15744.71;45423 B15744.83;36208 B15744.21;42199 B15744.22;45666 B15744.23;46220 B157\
      44.84;33403 B15744.53;45139 B15744.54;41204 B15744.55;45423 B15744.56;36208 B15744.25;45\
      666 B15744.26;42199 B15744.27;46220 B15744.69;41921 B15744.86;46383 B15744.46;46383 B157\
      44.72;46437 B15744.48;42273 B15744.29;46501 B15744.85;46501 B15744.87;46560 B15744.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13538 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-923335) 16777216, degreeTerms% "13538 1;13\
    544 -1;22970 -1;23968 -1;29156 -1;33949 -1;29366 -1;34044 -1;35935 -1;40034 -1;31416 -1;34\
    060 -1;38971 -1;40042 -1;39442 -1;40630 -1;44354 -1;44615 -1;38310 -1;44899 -1;41051 -1;45\
    323 -1;41252 -1;45425 -1;42219 -1;46221 -1;45133 -1;45423 -1;45665 -1;46220 -1;46385 -1;46\
    438 -1;46502 -1;46561 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13544 B15744.0;22970 B15744.62;23968 B15744.63;29156 B15744.2;33949 B15744.4;29366 B15744\
      .34;34044 B15744.36;35935 B15744.6;40034 B15744.8;31416 B15744.50;34060 B15744.52;38971 \
      B15744.10;40042 B15744.12;39442 B15744.38;40630 B15744.40;44354 B15744.14;44615 B15744.1\
      6;38310 B15744.58;44899 B15744.73;41051 B15744.18;45323 B15744.20;41252 B15744.42;45425 \
      B15744.83;42219 B15744.22;46221 B15744.84;45133 B15744.54;45423 B15744.65;45665 B15744.2\
      6;46220 B15744.28;46385 B15744.46;46438 B15744.48;46502 B15744.85;46561 B15744.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13538 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3657977) 67108864, degreeTerms% "13538 1;1\
    3543 -1;22977 -1;23968 -1;29164 -1;33949 -1;31434 -1;34044 -1;38989 -1;40034 -1;29370 -1;3\
    4060 -1;35923 -1;40042 -1;39470 -1;40630 -1;44363 -1;44615 -1;38296 -1;44899 -1;41047 -1;4\
    5323 -1;45157 -1;45425 -1;45680 -1;46221 -1;41202 -1;45423 -1;42197 -1;46220 -1;46390 -1;4\
    6438 -1;46505 -1;46561 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13543 B15744.0;22977 B15744.70;23968 B15744.63;29164 B15744.3;33949 B15744.4;31434 B15744\
      .35;34044 B15744.36;38989 B15744.7;40034 B15744.8;29370 B15744.51;34060 B15744.52;35923 \
      B15744.11;40042 B15744.12;39470 B15744.39;40630 B15744.40;44363 B15744.15;44615 B15744.1\
      6;38296 B15744.59;44899 B15744.73;41047 B15744.19;45323 B15744.20;45157 B15744.71;45425 \
      B15744.83;45680 B15744.23;46221 B15744.84;41202 B15744.55;45423 B15744.65;42197 B15744.2\
      7;46220 B15744.28;46390 B15744.81;46438 B15744.48;46505 B15744.87;46561 B15744.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13538 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-136319) 2097152, degreeTerms% "13538 1;13542 -\
    1;25720 -1;29156 -1;29164 -1;33949 -1;29818 -1;35935 -1;38989 -1;40034 -1;29802 -1;38971 -1;35\
    923 -1;40042 -1;40946 -1;44354 -1;44363 -1;44615 -1;29849 -1;41051 -1;41047 -1;45323 -1;36214 \
    -1;42219 -1;45680 -1;46221 -1;36205 -1;45665 -1;42197 -1;46220 -1;42262 -1;46502 -1;46505 -1;4\
    6561 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13542 B15744.0;25720 B15744.1;29156 B15744.2;29164 B15744.3;33949 B15744.4;29818 B15744.5;3593\
    5 B15744.6;38989 B15744.7;40034 B15744.8;29802 B15744.9;38971 B15744.10;35923 B15744.11;40042 \
    B15744.12;40946 B15744.76;44354 B15744.14;44363 B15744.15;44615 B15744.16;29849 B15744.77;4105\
    1 B15744.18;41047 B15744.19;45323 B15744.20;36214 B15744.21;42219 B15744.22;45680 B15744.23;46\
    221 B15744.84;36205 B15744.25;45665 B15744.26;42197 B15744.27;46220 B15744.28;42262 B15744.78;\
    46502 B15744.85;46505 B15744.87;46561 B15744.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13538 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1666271) 67108864, degreeTerms% "13538 1;1\
    3541 -1;26209 -1;29366 -1;31434 -1;34044 -1;29818 -1;35935 -1;38989 -1;40034 -1;37068 -1;3\
    9442 -1;39470 -1;40630 -1;40946 -1;44354 -1;44363 -1;44615 -1;33424 -1;41252 -1;45157 -1;4\
    5425 -1;36214 -1;42219 -1;45680 -1;46221 -1;41910 -1;46385 -1;46390 -1;46438 -1;42262 -1;4\
    6502 -1;46505 -1;46561 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13541 B15744.0;26209 B15744.33;29366 B15744.34;31434 B15744.35;34044 B15744.36;29818 B157\
      44.5;35935 B15744.6;38989 B15744.7;40034 B15744.8;37068 B15744.79;39442 B15744.38;39470 \
      B15744.39;40630 B15744.40;40946 B15744.76;44354 B15744.14;44363 B15744.15;44615 B15744.1\
      6;33424 B15744.41;41252 B15744.42;45157 B15744.71;45425 B15744.83;36214 B15744.21;42219 \
      B15744.22;45680 B15744.23;46221 B15744.84;41910 B15744.86;46385 B15744.46;46390 B15744.8\
      1;46438 B15744.48;42262 B15744.78;46502 B15744.85;46505 B15744.87;46561 B15744.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13538 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-65501) 2097152, degreeTerms% "13538 1;1354\
    0 -1;26175 -1;31416 -1;29370 -1;34060 -1;29802 -1;38971 -1;35923 -1;40042 -1;37068 -1;3944\
    2 -1;39470 -1;40630 -1;40946 -1;44354 -1;44363 -1;44615 -1;33397 -1;45133 -1;41202 -1;4542\
    3 -1;36205 -1;45665 -1;42197 -1;46220 -1;41910 -1;46385 -1;46390 -1;46438 -1;42262 -1;4650\
    2 -1;46505 -1;46561 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13540 B15744.0;26175 B15744.49;31416 B15744.50;29370 B15744.51;34060 B15744.52;29802 B15744.9;\
    38971 B15744.10;35923 B15744.11;40042 B15744.12;37068 B15744.79;39442 B15744.38;39470 B15744.3\
    9;40630 B15744.40;40946 B15744.76;44354 B15744.14;44363 B15744.15;44615 B15744.16;33397 B15744\
    .53;45133 B15744.54;41202 B15744.55;45423 B15744.65;36205 B15744.25;45665 B15744.26;42197 B157\
    44.27;46220 B15744.28;41910 B15744.86;46385 B15744.46;46390 B15744.81;46438 B15744.48;42262 B1\
    5744.78;46502 B15744.85;46505 B15744.87;46561 B15744.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13538 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (217105) 16777216, degreeTerms% "13538 1;13539 -\
    1;26991 -1;38310 -1;38296 -1;44899 -1;29849 -1;41051 -1;41047 -1;45323 -1;33424 -1;41252 -1;45\
    157 -1;45425 -1;36214 -1;42219 -1;45680 -1;46221 -1;33397 -1;45133 -1;41202 -1;45423 -1;36205 \
    -1;45665 -1;42197 -1;46220 -1;41910 -1;46385 -1;46390 -1;46438 -1;42262 -1;46502 -1;46505 -1;4\
    6561 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13539 B15744.0;26991 B15744.75;38310 B15744.58;38296 B15744.59;44899 B15744.73;29849 B157\
      44.77;41051 B15744.18;41047 B15744.19;45323 B15744.20;33424 B15744.41;41252 B15744.42;45\
      157 B15744.71;45425 B15744.83;36214 B15744.21;42219 B15744.22;45680 B15744.23;46221 B157\
      44.84;33397 B15744.53;45133 B15744.54;41202 B15744.55;45423 B15744.65;36205 B15744.25;45\
      665 B15744.26;42197 B15744.27;46220 B15744.28;41910 B15744.86;46385 B15744.46;46390 B157\
      44.81;46438 B15744.48;42262 B15744.78;46502 B15744.85;46505 B15744.87;46561 B15744.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15792
end
end

/- ENReplay.Batches.Degree.B0247 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15808


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13545 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2082445) 67108864, degreeTerms% "13545 1;13\
    551 -1;22971 -1;23969 -1;29152 -1;33950 -1;29362 -1;34045 -1;35928 -1;40035 -1;31417 -1;34\
    075 -1;38973 -1;40064 -1;39444 -1;40632 -1;44355 -1;44617 -1;38312 -1;44916 -1;41009 -1;45\
    326 -1;41193 -1;45428 -1;42142 -1;46222 -1;45138 -1;45443 -1;45656 -1;46248 -1;46371 -1;46\
    439 -1;46464 -1;46562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13551 B15744.0;22971 B15744.62;23969 B15744.63;29152 B15744.2;33950 B15744.4;29362 B15744\
      .34;34045 B15744.36;35928 B15744.6;40035 B15744.8;31417 B15744.50;34075 B15744.52;38973 \
      B15744.10;40064 B15744.12;39444 B15744.38;40632 B15744.40;44355 B15744.14;44617 B15744.1\
      6;38312 B15744.58;44916 B15744.60;41009 B15744.18;45326 B15744.20;41193 B15744.42;45428 \
      B15744.83;42142 B15744.22;46222 B15744.84;45138 B15744.54;45443 B15744.65;45656 B15744.2\
      6;46248 B15744.28;46371 B15744.88;46439 B15744.48;46464 B15744.30;46562 B15744.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13545 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2747679) 67108864, degreeTerms% "13545 1;13\
    550 -1;22998 -1;23969 -1;29190 -1;33950 -1;31449 -1;34045 -1;39006 -1;40035 -1;29391 -1;34\
    075 -1;35949 -1;40064 -1;39484 -1;40632 -1;44379 -1;44617 -1;38348 -1;44916 -1;41032 -1;45\
    326 -1;45134 -1;45428 -1;45632 -1;46222 -1;41206 -1;45443 -1;42180 -1;46248 -1;46382 -1;46\
    439 -1;46486 -1;46562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13550 B15744.0;22998 B15744.70;23969 B15744.63;29190 B15744.3;33950 B15744.4;31449 B15744\
      .35;34045 B15744.36;39006 B15744.7;40035 B15744.8;29391 B15744.51;34075 B15744.52;35949 \
      B15744.11;40064 B15744.12;39484 B15744.39;40632 B15744.40;44379 B15744.15;44617 B15744.1\
      6;38348 B15744.59;44916 B15744.60;41032 B15744.19;45326 B15744.20;45134 B15744.43;45428 \
      B15744.83;45632 B15744.23;46222 B15744.84;41206 B15744.55;45443 B15744.65;42180 B15744.2\
      7;46248 B15744.28;46382 B15744.47;46439 B15744.48;46486 B15744.31;46562 B15744.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13545 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-185867) 16777216, degreeTerms% "13545 1;13549 -\
    1;25708 -1;29152 -1;29190 -1;33950 -1;29763 -1;35928 -1;39006 -1;40035 -1;29786 -1;38973 -1;35\
    949 -1;40064 -1;40919 -1;44355 -1;44379 -1;44617 -1;29830 -1;41009 -1;41032 -1;45326 -1;36173 \
    -1;42142 -1;45632 -1;46222 -1;36185 -1;45656 -1;42180 -1;46248 -1;42235 -1;46464 -1;46486 -1;4\
    6562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13549 B15744.0;25708 B15744.1;29152 B15744.2;29190 B15744.3;33950 B15744.4;29763 B15744.5;3592\
    8 B15744.6;39006 B15744.7;40035 B15744.8;29786 B15744.9;38973 B15744.10;35949 B15744.11;40064 \
    B15744.12;40919 B15744.13;44355 B15744.14;44379 B15744.15;44617 B15744.16;29830 B15744.17;4100\
    9 B15744.18;41032 B15744.19;45326 B15744.20;36173 B15744.21;42142 B15744.22;45632 B15744.23;46\
    222 B15744.84;36185 B15744.25;45656 B15744.26;42180 B15744.27;46248 B15744.28;42235 B15744.29;\
    46464 B15744.30;46486 B15744.31;46562 B15744.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13545 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-390755) 33554432, degreeTerms% "13545 1;13548 -\
    1;26167 -1;29362 -1;31449 -1;34045 -1;29763 -1;35928 -1;39006 -1;40035 -1;37065 -1;39444 -1;39\
    484 -1;40632 -1;40919 -1;44355 -1;44379 -1;44617 -1;33384 -1;41193 -1;45134 -1;45428 -1;36173 \
    -1;42142 -1;45632 -1;46222 -1;41918 -1;46371 -1;46382 -1;46439 -1;42235 -1;46464 -1;46486 -1;4\
    6562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13548 B15744.0;26167 B15744.33;29362 B15744.34;31449 B15744.35;34045 B15744.36;29763 B157\
      44.5;35928 B15744.6;39006 B15744.7;40035 B15744.8;37065 B15744.79;39444 B15744.38;39484 \
      B15744.39;40632 B15744.40;40919 B15744.13;44355 B15744.14;44379 B15744.15;44617 B15744.1\
      6;33384 B15744.41;41193 B15744.42;45134 B15744.43;45428 B15744.83;36173 B15744.21;42142 \
      B15744.22;45632 B15744.23;46222 B15744.84;41918 B15744.45;46371 B15744.88;46382 B15744.4\
      7;46439 B15744.48;42235 B15744.29;46464 B15744.30;46486 B15744.31;46562 B15744.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13545 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (569463) 67108864, degreeTerms% "13545 1;1354\
    7 -1;26178 -1;31417 -1;29391 -1;34075 -1;29786 -1;38973 -1;35949 -1;40064 -1;37065 -1;3944\
    4 -1;39484 -1;40632 -1;40919 -1;44355 -1;44379 -1;44617 -1;33401 -1;45138 -1;41206 -1;4544\
    3 -1;36185 -1;45656 -1;42180 -1;46248 -1;41918 -1;46371 -1;46382 -1;46439 -1;42235 -1;4646\
    4 -1;46486 -1;46562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13547 B15744.0;26178 B15744.49;31417 B15744.50;29391 B15744.51;34075 B15744.52;29786 B15744.9;\
    38973 B15744.10;35949 B15744.11;40064 B15744.12;37065 B15744.79;39444 B15744.38;39484 B15744.3\
    9;40632 B15744.40;40919 B15744.13;44355 B15744.14;44379 B15744.15;44617 B15744.16;33401 B15744\
    .53;45138 B15744.54;41206 B15744.55;45443 B15744.65;36185 B15744.25;45656 B15744.26;42180 B157\
    44.27;46248 B15744.28;41918 B15744.45;46371 B15744.88;46382 B15744.47;46439 B15744.48;42235 B1\
    5744.29;46464 B15744.30;46486 B15744.31;46562 B15744.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13545 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-59649) 67108864, degreeTerms% "13545 1;1354\
    6 -1;27004 -1;38312 -1;38348 -1;44916 -1;29830 -1;41009 -1;41032 -1;45326 -1;33384 -1;4119\
    3 -1;45134 -1;45428 -1;36173 -1;42142 -1;45632 -1;46222 -1;33401 -1;45138 -1;41206 -1;4544\
    3 -1;36185 -1;45656 -1;42180 -1;46248 -1;41918 -1;46371 -1;46382 -1;46439 -1;42235 -1;4646\
    4 -1;46486 -1;46562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13546 B15744.0;27004 B15744.57;38312 B15744.58;38348 B15744.59;44916 B15744.60;29830 B157\
      44.17;41009 B15744.18;41032 B15744.19;45326 B15744.20;33384 B15744.41;41193 B15744.42;45\
      134 B15744.43;45428 B15744.83;36173 B15744.21;42142 B15744.22;45632 B15744.23;46222 B157\
      44.84;33401 B15744.53;45138 B15744.54;41206 B15744.55;45443 B15744.65;36185 B15744.25;45\
      656 B15744.26;42180 B15744.27;46248 B15744.28;41918 B15744.45;46371 B15744.88;46382 B157\
      44.47;46439 B15744.48;42235 B15744.29;46464 B15744.30;46486 B15744.31;46562 B15744.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13552 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-224749) 8388608, degreeTerms% "13552 1;1355\
    8 -1;22972 -1;23970 -1;29153 -1;33951 -1;29367 -1;34048 -1;35930 -1;40037 -1;31411 -1;3407\
    2 -1;38972 -1;40062 -1;39446 -1;40633 -1;44356 -1;44618 -1;38314 -1;44917 -1;41028 -1;4532\
    7 -1;41251 -1;45430 -1;42184 -1;46223 -1;45129 -1;45432 -1;45629 -1;46230 -1;46387 -1;4644\
    0 -1;46491 -1;46563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13558 B15744.0;22972 B15744.62;23970 B15744.63;29153 B15744.2;33951 B15744.4;29367 B15744\
      .34;34048 B15744.36;35930 B15744.6;40037 B15744.8;31411 B15744.50;34072 B15744.52;38972 \
      B15744.10;40062 B15744.12;39446 B15744.38;40633 B15744.40;44356 B15744.14;44618 B15744.1\
      6;38314 B15744.58;44917 B15744.60;41028 B15744.18;45327 B15744.20;41251 B15744.42;45430 \
      B15744.83;42184 B15744.22;46223 B15744.84;45129 B15744.64;45432 B15744.65;45629 B15744.2\
      6;46230 B15744.28;46387 B15744.66;46440 B15744.48;46491 B15744.30;46563 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13552 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1286329) 67108864, degreeTerms% "13552 1;13\
    557 -1;22997 -1;23970 -1;29185 -1;33951 -1;31469 -1;34048 -1;39007 -1;40037 -1;29386 -1;34\
    072 -1;35939 -1;40062 -1;39482 -1;40633 -1;44378 -1;44618 -1;38341 -1;44917 -1;41013 -1;45\
    327 -1;45164 -1;45430 -1;45659 -1;46223 -1;41187 -1;45432 -1;42138 -1;46230 -1;46367 -1;46\
    440 -1;46458 -1;46563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13557 B15744.0;22997 B15744.70;23970 B15744.63;29185 B15744.3;33951 B15744.4;31469 B15744\
      .35;34048 B15744.36;39007 B15744.7;40037 B15744.8;29386 B15744.51;34072 B15744.52;35939 \
      B15744.11;40062 B15744.12;39482 B15744.39;40633 B15744.40;44378 B15744.15;44618 B15744.1\
      6;38341 B15744.59;44917 B15744.60;41013 B15744.19;45327 B15744.20;45164 B15744.43;45430 \
      B15744.83;45659 B15744.23;46223 B15744.84;41187 B15744.55;45432 B15744.65;42138 B15744.2\
      7;46230 B15744.28;46367 B15744.81;46440 B15744.48;46458 B15744.31;46563 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13552 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-305927) 16777216, degreeTerms% "13552 1;13556 -\
    1;25710 -1;29153 -1;29185 -1;33951 -1;29790 -1;35930 -1;39007 -1;40037 -1;29759 -1;38972 -1;35\
    939 -1;40062 -1;40917 -1;44356 -1;44378 -1;44618 -1;29829 -1;41028 -1;41013 -1;45327 -1;36188 \
    -1;42184 -1;45659 -1;46223 -1;36170 -1;45629 -1;42138 -1;46230 -1;42233 -1;46491 -1;46458 -1;4\
    6563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13556 B15744.0;25710 B15744.89;29153 B15744.2;29185 B15744.3;33951 B15744.4;29790 B15744.5;359\
    30 B15744.6;39007 B15744.7;40037 B15744.8;29759 B15744.9;38972 B15744.10;35939 B15744.11;4006\
    2 B15744.12;40917 B15744.76;44356 B15744.14;44378 B15744.15;44618 B15744.16;29829 B15744.77;41\
    028 B15744.18;41013 B15744.19;45327 B15744.20;36188 B15744.21;42184 B15744.22;45659 B15744.23;\
    46223 B15744.84;36170 B15744.25;45629 B15744.26;42138 B15744.27;46230 B15744.28;42233 B15744.7\
    8;46491 B15744.30;46458 B15744.31;46563 B15744.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13552 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-541623) 33554432, degreeTerms% "13552 1;13555 -\
    1;26208 -1;29367 -1;31469 -1;34048 -1;29790 -1;35930 -1;39007 -1;40037 -1;37062 -1;39446 -1;39\
    482 -1;40633 -1;40917 -1;44356 -1;44378 -1;44618 -1;33436 -1;41251 -1;45164 -1;45430 -1;36188 \
    -1;42184 -1;45659 -1;46223 -1;41917 -1;46387 -1;46367 -1;46440 -1;42233 -1;46491 -1;46458 -1;4\
    6563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13555 B15744.0;26208 B15744.33;29367 B15744.34;31469 B15744.35;34048 B15744.36;29790 B157\
      44.5;35930 B15744.6;39007 B15744.7;40037 B15744.8;37062 B15744.79;39446 B15744.38;39482 \
      B15744.39;40633 B15744.40;40917 B15744.76;44356 B15744.14;44378 B15744.15;44618 B15744.1\
      6;33436 B15744.41;41251 B15744.42;45164 B15744.43;45430 B15744.83;36188 B15744.21;42184 \
      B15744.22;45659 B15744.23;46223 B15744.84;41917 B15744.74;46387 B15744.66;46367 B15744.8\
      1;46440 B15744.48;42233 B15744.78;46491 B15744.30;46458 B15744.31;46563 B15744.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13552 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1347745) 67108864, degreeTerms% "13552 1;1\
    3554 -1;26162 -1;31411 -1;29386 -1;34072 -1;29759 -1;38972 -1;35939 -1;40062 -1;37062 -1;3\
    9446 -1;39482 -1;40633 -1;40917 -1;44356 -1;44378 -1;44618 -1;33376 -1;45129 -1;41187 -1;4\
    5432 -1;36170 -1;45629 -1;42138 -1;46230 -1;41917 -1;46387 -1;46367 -1;46440 -1;42233 -1;4\
    6491 -1;46458 -1;46563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13554 B15744.0;26162 B15744.49;31411 B15744.50;29386 B15744.51;34072 B15744.52;29759 B15744.9;\
    38972 B15744.10;35939 B15744.11;40062 B15744.12;37062 B15744.79;39446 B15744.38;39482 B15744.3\
    9;40633 B15744.40;40917 B15744.76;44356 B15744.14;44378 B15744.15;44618 B15744.16;33376 B15744\
    .53;45129 B15744.64;41187 B15744.55;45432 B15744.65;36170 B15744.25;45629 B15744.26;42138 B157\
    44.27;46230 B15744.28;41917 B15744.74;46387 B15744.66;46367 B15744.81;46440 B15744.48;42233 B1\
    5744.78;46491 B15744.30;46458 B15744.31;46563 B15744.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13552 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2965151) 67108864, degreeTerms% "13552 1;1\
    3553 -1;27003 -1;38314 -1;38341 -1;44917 -1;29829 -1;41028 -1;41013 -1;45327 -1;33436 -1;4\
    1251 -1;45164 -1;45430 -1;36188 -1;42184 -1;45659 -1;46223 -1;33376 -1;45129 -1;41187 -1;4\
    5432 -1;36170 -1;45629 -1;42138 -1;46230 -1;41917 -1;46387 -1;46367 -1;46440 -1;42233 -1;4\
    6491 -1;46458 -1;46563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13553 B15744.0;27003 B15744.75;38314 B15744.58;38341 B15744.59;44917 B15744.60;29829 B157\
      44.77;41028 B15744.18;41013 B15744.19;45327 B15744.20;33436 B15744.41;41251 B15744.42;45\
      164 B15744.43;45430 B15744.83;36188 B15744.21;42184 B15744.22;45659 B15744.23;46223 B157\
      44.84;33376 B15744.53;45129 B15744.64;41187 B15744.55;45432 B15744.65;36170 B15744.25;45\
      629 B15744.26;42138 B15744.27;46230 B15744.28;41917 B15744.74;46387 B15744.66;46367 B157\
      44.81;46440 B15744.48;42233 B15744.78;46491 B15744.30;46458 B15744.31;46563 B15744.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13559 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1114475) 33554432, degreeTerms% "13559 1;1\
    3565 -1;22973 -1;23971 -1;29157 -1;33953 -1;29363 -1;34046 -1;35933 -1;40039 -1;31412 -1;3\
    4073 -1;38975 -1;40066 -1;39443 -1;40631 -1;44358 -1;44619 -1;38316 -1;44918 -1;41054 -1;4\
    5328 -1;41223 -1;45429 -1;42205 -1;46224 -1;45130 -1;45442 -1;45664 -1;46253 -1;46386 -1;4\
    6441 -1;46503 -1;46564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13565 B15744.0;22973 B15744.62;23971 B15744.63;29157 B15744.2;33953 B15744.4;29363 B15744\
      .34;34046 B15744.36;35933 B15744.6;40039 B15744.8;31412 B15744.50;34073 B15744.52;38975 \
      B15744.10;40066 B15744.12;39443 B15744.38;40631 B15744.40;44358 B15744.14;44619 B15744.1\
      6;38316 B15744.58;44918 B15744.60;41054 B15744.18;45328 B15744.20;41223 B15744.42;45429 \
      B15744.83;42205 B15744.22;46224 B15744.84;45130 B15744.54;45442 B15744.65;45664 B15744.2\
      6;46253 B15744.28;46386 B15744.88;46441 B15744.48;46503 B15744.85;46564 B15744.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13559 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-51977) 1048576, degreeTerms% "13559 1;1356\
    4 -1;22999 -1;23971 -1;29199 -1;33953 -1;31455 -1;34046 -1;39009 -1;40039 -1;29387 -1;3407\
    3 -1;35954 -1;40066 -1;39481 -1;40631 -1;44380 -1;44619 -1;38351 -1;44918 -1;41068 -1;4532\
    8 -1;45149 -1;45429 -1;45672 -1;46224 -1;41200 -1;45442 -1;42196 -1;46253 -1;46380 -1;4644\
    1 -1;46500 -1;46564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13564 B15744.0;22999 B15744.70;23971 B15744.63;29199 B15744.3;33953 B15744.4;31455 B15744\
      .35;34046 B15744.36;39009 B15744.7;40039 B15744.8;29387 B15744.51;34073 B15744.52;35954 \
      B15744.11;40066 B15744.12;39481 B15744.39;40631 B15744.40;44380 B15744.15;44619 B15744.1\
      6;38351 B15744.59;44918 B15744.60;41068 B15744.19;45328 B15744.20;45149 B15744.71;45429 \
      B15744.83;45672 B15744.23;46224 B15744.84;41200 B15744.55;45442 B15744.65;42196 B15744.2\
      7;46253 B15744.28;46380 B15744.81;46441 B15744.48;46500 B15744.31;46564 B15744.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13559 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2321289) 33554432, degreeTerms% "13559 1;1\
    3563 -1;25721 -1;29157 -1;29199 -1;33953 -1;29808 -1;35933 -1;39009 -1;40039 -1;29800 -1;3\
    8975 -1;35954 -1;40066 -1;40939 -1;44358 -1;44380 -1;44619 -1;29855 -1;41054 -1;41068 -1;4\
    5328 -1;36202 -1;42205 -1;45672 -1;46224 -1;36199 -1;45664 -1;42196 -1;46253 -1;42267 -1;4\
    6503 -1;46500 -1;46564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13563 B15744.0;25721 B15744.1;29157 B15744.2;29199 B15744.3;33953 B15744.4;29808 B15744.5;3593\
    3 B15744.6;39009 B15744.7;40039 B15744.8;29800 B15744.9;38975 B15744.10;35954 B15744.11;40066 \
    B15744.12;40939 B15744.76;44358 B15744.14;44380 B15744.15;44619 B15744.16;29855 B15744.77;4105\
    4 B15744.18;41068 B15744.19;45328 B15744.20;36202 B15744.21;42205 B15744.22;45672 B15744.23;46\
    224 B15744.84;36199 B15744.25;45664 B15744.26;42196 B15744.27;46253 B15744.28;42267 B15744.78;\
    46503 B15744.85;46500 B15744.31;46564 B15744.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13559 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-795407) 33554432, degreeTerms% "13559 1;13\
    562 -1;26184 -1;29363 -1;31455 -1;34046 -1;29808 -1;35933 -1;39009 -1;40039 -1;37056 -1;39\
    443 -1;39481 -1;40631 -1;40939 -1;44358 -1;44380 -1;44619 -1;33394 -1;41223 -1;45149 -1;45\
    429 -1;36202 -1;42205 -1;45672 -1;46224 -1;41916 -1;46386 -1;46380 -1;46441 -1;42267 -1;46\
    503 -1;46500 -1;46564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13562 B15744.0;26184 B15744.33;29363 B15744.34;31455 B15744.35;34046 B15744.36;29808 B157\
      44.5;35933 B15744.6;39009 B15744.7;40039 B15744.8;37056 B15744.79;39443 B15744.38;39481 \
      B15744.39;40631 B15744.40;40939 B15744.76;44358 B15744.14;44380 B15744.15;44619 B15744.1\
      6;33394 B15744.41;41223 B15744.42;45149 B15744.71;45429 B15744.83;36202 B15744.21;42205 \
      B15744.22;45672 B15744.23;46224 B15744.84;41916 B15744.86;46386 B15744.88;46380 B15744.8\
      1;46441 B15744.48;42267 B15744.78;46503 B15744.85;46500 B15744.31;46564 B15744.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15824


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13559 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5903789) 67108864, degreeTerms% "13559 1;13\
    561 -1;26172 -1;31412 -1;29387 -1;34073 -1;29800 -1;38975 -1;35954 -1;40066 -1;37056 -1;39\
    443 -1;39481 -1;40631 -1;40939 -1;44358 -1;44380 -1;44619 -1;33386 -1;45130 -1;41200 -1;45\
    442 -1;36199 -1;45664 -1;42196 -1;46253 -1;41916 -1;46386 -1;46380 -1;46441 -1;42267 -1;46\
    503 -1;46500 -1;46564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13561 B15744.0;26172 B15744.49;31412 B15744.50;29387 B15744.51;34073 B15744.52;29800 B15744.9;\
    38975 B15744.10;35954 B15744.11;40066 B15744.12;37056 B15744.79;39443 B15744.38;39481 B15744.3\
    9;40631 B15744.40;40939 B15744.76;44358 B15744.14;44380 B15744.15;44619 B15744.16;33386 B15744\
    .53;45130 B15744.54;41200 B15744.55;45442 B15744.65;36199 B15744.25;45664 B15744.26;42196 B157\
    44.27;46253 B15744.28;41916 B15744.86;46386 B15744.88;46380 B15744.81;46441 B15744.48;42267 B1\
    5744.78;46503 B15744.85;46500 B15744.31;46564 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13559 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-711917) 16777216, degreeTerms% "13559 1;13560 -\
    1;27011 -1;38316 -1;38351 -1;44918 -1;29855 -1;41054 -1;41068 -1;45328 -1;33394 -1;41223 -1;45\
    149 -1;45429 -1;36202 -1;42205 -1;45672 -1;46224 -1;33386 -1;45130 -1;41200 -1;45442 -1;36199 \
    -1;45664 -1;42196 -1;46253 -1;41916 -1;46386 -1;46380 -1;46441 -1;42267 -1;46503 -1;46500 -1;4\
    6564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13560 B15744.0;27011 B15744.75;38316 B15744.58;38351 B15744.59;44918 B15744.60;29855 B157\
      44.77;41054 B15744.18;41068 B15744.19;45328 B15744.20;33394 B15744.41;41223 B15744.42;45\
      149 B15744.71;45429 B15744.83;36202 B15744.21;42205 B15744.22;45672 B15744.23;46224 B157\
      44.84;33386 B15744.53;45130 B15744.54;41200 B15744.55;45442 B15744.65;36199 B15744.25;45\
      664 B15744.26;42196 B15744.27;46253 B15744.28;41916 B15744.86;46386 B15744.88;46380 B157\
      44.81;46441 B15744.48;42267 B15744.78;46503 B15744.85;46500 B15744.31;46564 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13566 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-107851) 16777216, degreeTerms% "13566 1;13572 -\
    1;22974 -1;23972 -1;29158 -1;33962 -1;29368 -1;34059 -1;35918 -1;40040 -1;31428 -1;34089 -1;38\
    987 -1;40074 -1;39469 -1;40645 -1;44361 -1;44620 -1;38287 -1;44893 -1;41042 -1;45329 -1;41236 \
    -1;45420 -1;42208 -1;46213 -1;45150 -1;45450 -1;45682 -1;46254 -1;46388 -1;46442 -1;46504 -1;4\
    6565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13572 B15744.0;22974 B15744.62;23972 B15744.63;29158 B15744.2;33962 B15744.4;29368 B15744\
      .34;34059 B15744.36;35918 B15744.6;40040 B15744.8;31428 B15744.50;34089 B15744.52;38987 \
      B15744.10;40074 B15744.12;39469 B15744.38;40645 B15744.40;44361 B15744.14;44620 B15744.1\
      6;38287 B15744.58;44893 B15744.60;41042 B15744.18;45329 B15744.20;41236 B15744.42;45420 \
      B15744.44;42208 B15744.22;46213 B15744.24;45150 B15744.54;45450 B15744.56;45682 B15744.2\
      6;46254 B15744.69;46388 B15744.46;46442 B15744.48;46504 B15744.85;46565 B15744.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13566 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-344205) 67108864, degreeTerms% "13566 1;13571 -\
    1;23000 -1;23972 -1;29200 -1;33962 -1;31470 -1;34059 -1;39011 -1;40040 -1;29410 -1;34089 -1;35\
    959 -1;40074 -1;39493 -1;40645 -1;44382 -1;44620 -1;38325 -1;44893 -1;41060 -1;45329 -1;45158 \
    -1;45420 -1;45675 -1;46213 -1;41261 -1;45450 -1;42222 -1;46254 -1;46393 -1;46442 -1;46507 -1;4\
    6565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13571 B15744.0;23000 B15744.70;23972 B15744.63;29200 B15744.3;33962 B15744.4;31470 B15744\
      .35;34059 B15744.36;39011 B15744.7;40040 B15744.8;29410 B15744.51;34089 B15744.52;35959 \
      B15744.11;40074 B15744.12;39493 B15744.39;40645 B15744.40;44382 B15744.15;44620 B15744.1\
      6;38325 B15744.59;44893 B15744.60;41060 B15744.19;45329 B15744.20;45158 B15744.43;45420 \
      B15744.44;45675 B15744.23;46213 B15744.24;41261 B15744.55;45450 B15744.56;42222 B15744.2\
      7;46254 B15744.69;46393 B15744.81;46442 B15744.48;46507 B15744.87;46565 B15744.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13566 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-265843) 4194304, degreeTerms% "13566 1;1357\
    0 -1;25722 -1;29158 -1;29200 -1;33962 -1;29814 -1;35918 -1;39011 -1;40040 -1;29819 -1;3898\
    7 -1;35959 -1;40074 -1;40952 -1;44361 -1;44382 -1;44620 -1;29845 -1;41042 -1;41060 -1;4532\
    9 -1;36209 -1;42208 -1;45675 -1;46213 -1;36212 -1;45682 -1;42222 -1;46254 -1;42258 -1;4650\
    4 -1;46507 -1;46565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13570 B15744.0;25722 B15744.1;29158 B15744.2;29200 B15744.3;33962 B15744.4;29814 B15744.5;3591\
    8 B15744.6;39011 B15744.7;40040 B15744.8;29819 B15744.9;38987 B15744.10;35959 B15744.11;40074 \
    B15744.12;40952 B15744.13;44361 B15744.14;44382 B15744.15;44620 B15744.16;29845 B15744.17;4104\
    2 B15744.18;41060 B15744.19;45329 B15744.20;36209 B15744.21;42208 B15744.22;45675 B15744.23;46\
    213 B15744.24;36212 B15744.25;45682 B15744.26;42222 B15744.27;46254 B15744.69;42258 B15744.29;\
    46504 B15744.85;46507 B15744.87;46565 B15744.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13566 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-749627) 16777216, degreeTerms% "13566 1;13569 -\
    1;26201 -1;29368 -1;31470 -1;34059 -1;29814 -1;35918 -1;39011 -1;40040 -1;37089 -1;39469 -1;39\
    493 -1;40645 -1;40952 -1;44361 -1;44382 -1;44620 -1;33412 -1;41236 -1;45158 -1;45420 -1;36209 \
    -1;42208 -1;45675 -1;46213 -1;41907 -1;46388 -1;46393 -1;46442 -1;42258 -1;46504 -1;46507 -1;4\
    6565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13569 B15744.0;26201 B15744.33;29368 B15744.34;31470 B15744.35;34059 B15744.36;29814 B157\
      44.5;35918 B15744.6;39011 B15744.7;40040 B15744.8;37089 B15744.37;39469 B15744.38;39493 \
      B15744.39;40645 B15744.40;40952 B15744.13;44361 B15744.14;44382 B15744.15;44620 B15744.1\
      6;33412 B15744.41;41236 B15744.42;45158 B15744.43;45420 B15744.44;36209 B15744.21;42208 \
      B15744.22;45675 B15744.23;46213 B15744.24;41907 B15744.45;46388 B15744.46;46393 B15744.8\
      1;46442 B15744.48;42258 B15744.29;46504 B15744.85;46507 B15744.87;46565 B15744.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13566 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1171465) 33554432, degreeTerms% "13566 1;13\
    568 -1;26215 -1;31428 -1;29410 -1;34089 -1;29819 -1;38987 -1;35959 -1;40074 -1;37089 -1;39\
    469 -1;39493 -1;40645 -1;40952 -1;44361 -1;44382 -1;44620 -1;33419 -1;45150 -1;41261 -1;45\
    450 -1;36212 -1;45682 -1;42222 -1;46254 -1;41907 -1;46388 -1;46393 -1;46442 -1;42258 -1;46\
    504 -1;46507 -1;46565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13568 B15744.0;26215 B15744.49;31428 B15744.50;29410 B15744.51;34089 B15744.52;29819 B15744.9;\
    38987 B15744.10;35959 B15744.11;40074 B15744.12;37089 B15744.37;39469 B15744.38;39493 B15744.3\
    9;40645 B15744.40;40952 B15744.13;44361 B15744.14;44382 B15744.15;44620 B15744.16;33419 B15744\
    .53;45150 B15744.54;41261 B15744.55;45450 B15744.56;36212 B15744.25;45682 B15744.26;42222 B157\
    44.27;46254 B15744.69;41907 B15744.45;46388 B15744.46;46393 B15744.81;46442 B15744.48;42258 B1\
    5744.29;46504 B15744.85;46507 B15744.87;46565 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13566 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-37605) 1048576, degreeTerms% "13566 1;1356\
    7 -1;26983 -1;38287 -1;38325 -1;44893 -1;29845 -1;41042 -1;41060 -1;45329 -1;33412 -1;4123\
    6 -1;45158 -1;45420 -1;36209 -1;42208 -1;45675 -1;46213 -1;33419 -1;45150 -1;41261 -1;4545\
    0 -1;36212 -1;45682 -1;42222 -1;46254 -1;41907 -1;46388 -1;46393 -1;46442 -1;42258 -1;4650\
    4 -1;46507 -1;46565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13567 B15744.0;26983 B15744.57;38287 B15744.58;38325 B15744.59;44893 B15744.60;29845 B157\
      44.17;41042 B15744.18;41060 B15744.19;45329 B15744.20;33412 B15744.41;41236 B15744.42;45\
      158 B15744.43;45420 B15744.44;36209 B15744.21;42208 B15744.22;45675 B15744.23;46213 B157\
      44.24;33419 B15744.53;45150 B15744.54;41261 B15744.55;45450 B15744.56;36212 B15744.25;45\
      682 B15744.26;42222 B15744.27;46254 B15744.69;41907 B15744.45;46388 B15744.46;46393 B157\
      44.81;46442 B15744.48;42258 B15744.29;46504 B15744.85;46507 B15744.87;46565 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13573 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (314863) 67108864, degreeTerms% "13573 1;1357\
    7 -1;22978 -1;23974 -1;29165 -1;33963 -1;29375 -1;34063 -2;35925 -1;40044 -2;31435 -1;3899\
    0 -1;39472 -1;40646 -1;44364 -1;44621 -1;38291 -1;44897 -1;41045 -1;45330 -1;41241 -1;4542\
    9 -2;42212 -1;46224 -2;45151 -1;45677 -1;46392 -1;46443 -1;46506 -1;46566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13577 B15744.61;22978 B15744.62;23974 B15744.63;29165 B15744.2;33963 B15744.4;29375 B15744.34;\
    34063 B15744.36;35925 B15744.6;40044 B15744.8;31435 B15744.50;34063 B15744.52;38990 B15744.10;\
    40044 B15744.12;39472 B15744.38;40646 B15744.40;44364 B15744.14;44621 B15744.16;38291 B15744.5\
    8;44897 B15744.60;41045 B15744.18;45330 B15744.20;41241 B15744.42;45429 B15744.44;42212 B15744\
    .22;46224 B15744.24;45151 B15744.54;45429 B15744.65;45677 B15744.26;46224 B15744.28;46392 B157\
    44.46;46443 B15744.48;46506 B15744.85;46566 B15744.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13573 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (314863) 67108864, degreeTerms% "13573 1;1357\
    7 -1;22978 -1;23974 -1;29165 -1;33963 -1;31435 -1;34063 -2;38990 -1;40044 -2;29375 -1;3592\
    5 -1;39472 -1;40646 -1;44364 -1;44621 -1;38291 -1;44897 -1;41045 -1;45330 -1;45151 -1;4542\
    9 -2;45677 -1;46224 -2;41241 -1;42212 -1;46392 -1;46443 -1;46506 -1;46566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13577 B15744.61;22978 B15744.62;23974 B15744.63;29165 B15744.2;33963 B15744.4;29375 B15744.34;\
    34063 B15744.36;35925 B15744.6;40044 B15744.8;31435 B15744.50;34063 B15744.52;38990 B15744.10;\
    40044 B15744.12;39472 B15744.38;40646 B15744.40;44364 B15744.14;44621 B15744.16;38291 B15744.5\
    8;44897 B15744.60;41045 B15744.18;45330 B15744.20;41241 B15744.42;45429 B15744.44;42212 B15744\
    .22;46224 B15744.24;45151 B15744.54;45429 B15744.65;45677 B15744.26;46224 B15744.28;46392 B157\
    44.46;46443 B15744.48;46506 B15744.85;46566 B15744.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13573 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-6489601) 67108864, degreeTerms% "13573 1;1\
    3576 -1;25723 -1;29165 -2;33963 -1;29816 -2;35925 -2;38990 -2;40044 -2;40953 -1;44364 -2;4\
    4621 -1;29846 -1;41045 -2;45330 -1;36210 -2;42212 -2;45677 -2;46224 -2;42259 -1;46506 -2;4\
    6566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13576 B15744.0;25723 B15744.1;29165 B15744.2;29165 B15744.3;33963 B15744.4;29816 B15744.5;3592\
    5 B15744.6;38990 B15744.7;40044 B15744.8;29816 B15744.9;38990 B15744.10;35925 B15744.11;40044 \
    B15744.12;40953 B15744.13;44364 B15744.14;44364 B15744.15;44621 B15744.16;29846 B15744.17;4104\
    5 B15744.18;41045 B15744.19;45330 B15744.20;36210 B15744.21;42212 B15744.22;45677 B15744.23;46\
    224 B15744.24;36210 B15744.25;45677 B15744.26;42212 B15744.27;46224 B15744.28;42259 B15744.29;\
    46506 B15744.85;46506 B15744.87;46566 B15744.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13573 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (144943) 16777216, degreeTerms% "13573 1;13575 -\
    1;26205 -1;29375 -1;31435 -1;34063 -1;29816 -1;35925 -1;38990 -1;40044 -1;37090 -1;39472 -2;40\
    646 -1;40953 -1;44364 -2;44621 -1;33413 -1;41241 -1;45151 -1;45429 -1;36210 -1;42212 -1;45677 \
    -1;46224 -1;41908 -1;46392 -2;46443 -1;42259 -1;46506 -2;46566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13575 B15744.61;26205 B15744.33;29375 B15744.34;31435 B15744.35;34063 B15744.36;29816 B15\
      744.5;35925 B15744.6;38990 B15744.7;40044 B15744.8;37090 B15744.37;39472 B15744.38;3947\
      2 B15744.39;40646 B15744.40;40953 B15744.13;44364 B15744.14;44364 B15744.15;44621 B15744\
      .16;33413 B15744.41;41241 B15744.42;45151 B15744.71;45429 B15744.44;36210 B15744.21;4221\
      2 B15744.22;45677 B15744.23;46224 B15744.24;41908 B15744.86;46392 B15744.46;46392 B15744\
      .72;46443 B15744.48;42259 B15744.29;46506 B15744.85;46506 B15744.87;46566 B15744.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13573 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (144943) 16777216, degreeTerms% "13573 1;13575 -\
    1;26205 -1;31435 -1;29375 -1;34063 -1;29816 -1;38990 -1;35925 -1;40044 -1;37090 -1;39472 -2;40\
    646 -1;40953 -1;44364 -2;44621 -1;33413 -1;45151 -1;41241 -1;45429 -1;36210 -1;45677 -1;42212 \
    -1;46224 -1;41908 -1;46392 -2;46443 -1;42259 -1;46506 -2;46566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13575 B15744.61;26205 B15744.33;29375 B15744.34;31435 B15744.35;34063 B15744.36;29816 B15\
      744.5;35925 B15744.6;38990 B15744.7;40044 B15744.8;37090 B15744.37;39472 B15744.38;3947\
      2 B15744.39;40646 B15744.40;40953 B15744.13;44364 B15744.14;44364 B15744.15;44621 B15744\
      .16;33413 B15744.41;41241 B15744.42;45151 B15744.71;45429 B15744.44;36210 B15744.21;4221\
      2 B15744.22;45677 B15744.23;46224 B15744.24;41908 B15744.86;46392 B15744.46;46392 B15744\
      .72;46443 B15744.48;42259 B15744.29;46506 B15744.85;46506 B15744.87;46566 B15744.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13573 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (17793) 4194304, degreeTerms% "13573 1;13574 -1;\
    26984 -1;38291 -2;44897 -1;29846 -1;41045 -2;45330 -1;33413 -2;41241 -2;45151 -2;45429 -2;3621\
    0 -2;42212 -2;45677 -2;46224 -2;41908 -1;46392 -2;46443 -1;42259 -1;46506 -2;46566 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13574 B15744.0;26984 B15744.57;38291 B15744.58;38291 B15744.59;44897 B15744.60;29846 B157\
      44.17;41045 B15744.18;41045 B15744.19;45330 B15744.20;33413 B15744.41;41241 B15744.42;45\
      151 B15744.71;45429 B15744.44;36210 B15744.21;42212 B15744.22;45677 B15744.23;46224 B157\
      44.24;33413 B15744.53;45151 B15744.54;41241 B15744.55;45429 B15744.65;36210 B15744.25;45\
      677 B15744.26;42212 B15744.27;46224 B15744.28;41908 B15744.86;46392 B15744.46;46392 B157\
      44.72;46443 B15744.48;42259 B15744.29;46506 B15744.85;46506 B15744.87;46566 B15744.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13578 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1488485) 67108864, degreeTerms% "13578 1;1\
    3584 -1;22979 -1;23976 -1;29161 -1;33964 -1;29371 -1;34064 -1;35920 -1;40045 -1;31436 -1;3\
    4093 -1;38992 -1;40077 -1;39474 -1;40648 -1;44365 -1;44623 -1;38293 -1;44902 -1;41008 -1;4\
    5333 -1;41191 -1;45422 -1;42140 -1;46215 -1;45156 -1;45453 -1;45660 -1;46251 -1;46368 -1;4\
    6444 -1;46460 -1;46567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13584 B15744.0;22979 B15744.62;23976 B15744.63;29161 B15744.2;33964 B15744.4;29371 B15744\
      .34;34064 B15744.36;35920 B15744.6;40045 B15744.8;31436 B15744.50;34093 B15744.52;38992 \
      B15744.10;40077 B15744.12;39474 B15744.38;40648 B15744.40;44365 B15744.14;44623 B15744.1\
      6;38293 B15744.58;44902 B15744.60;41008 B15744.18;45333 B15744.20;41191 B15744.42;45422 \
      B15744.44;42140 B15744.22;46215 B15744.24;45156 B15744.54;45453 B15744.56;45660 B15744.2\
      6;46251 B15744.28;46368 B15744.88;46444 B15744.48;46460 B15744.30;46567 B15744.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13578 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-32477) 2097152, degreeTerms% "13578 1;1358\
    3 -1;23002 -1;23976 -1;29191 -1;33964 -1;31450 -1;34064 -1;39012 -1;40045 -1;29411 -1;3409\
    3 -1;35952 -1;40077 -1;39497 -1;40648 -1;44384 -1;44623 -1;38329 -1;44902 -1;41030 -1;4533\
    3 -1;45133 -1;45422 -1;45631 -1;46215 -1;41259 -1;45453 -1;42186 -1;46251 -1;46385 -1;4644\
    4 -1;46489 -1;46567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13583 B15744.0;23002 B15744.70;23976 B15744.63;29191 B15744.3;33964 B15744.4;31450 B15744\
      .35;34064 B15744.36;39012 B15744.7;40045 B15744.8;29411 B15744.51;34093 B15744.52;35952 \
      B15744.11;40077 B15744.12;39497 B15744.39;40648 B15744.40;44384 B15744.15;44623 B15744.1\
      6;38329 B15744.59;44902 B15744.60;41030 B15744.19;45333 B15744.20;45133 B15744.43;45422 \
      B15744.44;45631 B15744.23;46215 B15744.24;41259 B15744.55;45453 B15744.56;42186 B15744.2\
      7;46251 B15744.28;46385 B15744.47;46444 B15744.48;46489 B15744.31;46567 B15744.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15840


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13578 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-914137) 67108864, degreeTerms% "13578 1;13582 -\
    1;25709 -1;29161 -1;29191 -1;33964 -1;29762 -1;35920 -1;39012 -1;40045 -1;29791 -1;38992 -1;35\
    952 -1;40077 -1;40921 -1;44365 -1;44384 -1;44623 -1;29825 -1;41008 -1;41030 -1;45333 -1;36171 \
    -1;42140 -1;45631 -1;46215 -1;36187 -1;45660 -1;42186 -1;46251 -1;42229 -1;46460 -1;46489 -1;4\
    6567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13582 B15744.0;25709 B15744.1;29161 B15744.2;29191 B15744.3;33964 B15744.4;29762 B15744.5;3592\
    0 B15744.6;39012 B15744.7;40045 B15744.8;29791 B15744.9;38992 B15744.10;35952 B15744.11;40077 \
    B15744.12;40921 B15744.13;44365 B15744.14;44384 B15744.15;44623 B15744.16;29825 B15744.17;4100\
    8 B15744.18;41030 B15744.19;45333 B15744.20;36171 B15744.21;42140 B15744.22;45631 B15744.23;46\
    215 B15744.24;36187 B15744.25;45660 B15744.26;42186 B15744.27;46251 B15744.28;42229 B15744.29;\
    46460 B15744.30;46489 B15744.31;46567 B15744.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13578 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1268177) 67108864, degreeTerms% "13578 1;13\
    581 -1;26166 -1;29371 -1;31450 -1;34064 -1;29762 -1;35920 -1;39012 -1;40045 -1;37076 -1;39\
    474 -1;39497 -1;40648 -1;40921 -1;44365 -1;44384 -1;44623 -1;33378 -1;41191 -1;45133 -1;45\
    422 -1;36171 -1;42140 -1;45631 -1;46215 -1;41909 -1;46368 -1;46385 -1;46444 -1;42229 -1;46\
    460 -1;46489 -1;46567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13581 B15744.0;26166 B15744.33;29371 B15744.34;31450 B15744.35;34064 B15744.36;29762 B157\
      44.5;35920 B15744.6;39012 B15744.7;40045 B15744.8;37076 B15744.37;39474 B15744.38;39497 \
      B15744.39;40648 B15744.40;40921 B15744.13;44365 B15744.14;44384 B15744.15;44623 B15744.1\
      6;33378 B15744.41;41191 B15744.42;45133 B15744.43;45422 B15744.44;36171 B15744.21;42140 \
      B15744.22;45631 B15744.23;46215 B15744.24;41909 B15744.45;46368 B15744.88;46385 B15744.4\
      7;46444 B15744.48;42229 B15744.29;46460 B15744.30;46489 B15744.31;46567 B15744.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13578 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1973249) 67108864, degreeTerms% "13578 1;13\
    580 -1;26214 -1;31436 -1;29411 -1;34093 -1;29791 -1;38992 -1;35952 -1;40077 -1;37076 -1;39\
    474 -1;39497 -1;40648 -1;40921 -1;44365 -1;44384 -1;44623 -1;33422 -1;45156 -1;41259 -1;45\
    453 -1;36187 -1;45660 -1;42186 -1;46251 -1;41909 -1;46368 -1;46385 -1;46444 -1;42229 -1;46\
    460 -1;46489 -1;46567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13580 B15744.0;26214 B15744.49;31436 B15744.50;29411 B15744.51;34093 B15744.52;29791 B15744.9;\
    38992 B15744.10;35952 B15744.11;40077 B15744.12;37076 B15744.37;39474 B15744.38;39497 B15744.3\
    9;40648 B15744.40;40921 B15744.13;44365 B15744.14;44384 B15744.15;44623 B15744.16;33422 B15744\
    .53;45156 B15744.54;41259 B15744.55;45453 B15744.56;36187 B15744.25;45660 B15744.26;42186 B157\
    44.27;46251 B15744.28;41909 B15744.45;46368 B15744.88;46385 B15744.47;46444 B15744.48;42229 B1\
    5744.29;46460 B15744.30;46489 B15744.31;46567 B15744.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13578 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-619303) 33554432, degreeTerms% "13578 1;13579 -\
    1;26986 -1;38293 -1;38329 -1;44902 -1;29825 -1;41008 -1;41030 -1;45333 -1;33378 -1;41191 -1;45\
    133 -1;45422 -1;36171 -1;42140 -1;45631 -1;46215 -1;33422 -1;45156 -1;41259 -1;45453 -1;36187 \
    -1;45660 -1;42186 -1;46251 -1;41909 -1;46368 -1;46385 -1;46444 -1;42229 -1;46460 -1;46489 -1;4\
    6567 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13579 B15744.0;26986 B15744.57;38293 B15744.58;38329 B15744.59;44902 B15744.60;29825 B157\
      44.17;41008 B15744.18;41030 B15744.19;45333 B15744.20;33378 B15744.41;41191 B15744.42;45\
      133 B15744.43;45422 B15744.44;36171 B15744.21;42140 B15744.22;45631 B15744.23;46215 B157\
      44.24;33422 B15744.53;45156 B15744.54;41259 B15744.55;45453 B15744.56;36187 B15744.25;45\
      660 B15744.26;42186 B15744.27;46251 B15744.28;41909 B15744.45;46368 B15744.88;46385 B157\
      44.47;46444 B15744.48;42229 B15744.29;46460 B15744.30;46489 B15744.31;46567 B15744.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13585 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-967221) 33554432, degreeTerms% "13585 1;13591 -\
    1;22980 -1;23977 -1;29162 -1;33965 -1;29376 -1;34067 -1;35922 -1;40047 -1;31430 -1;34090 -1;38\
    991 -1;40075 -1;39476 -1;40649 -1;44366 -1;44624 -1;38295 -1;44903 -1;41027 -1;45334 -1;41240 \
    -1;45427 -1;42182 -1;46218 -1;45137 -1;45438 -1;45633 -1;46234 -1;46384 -1;46445 -1;46488 -1;4\
    6568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13591 B15744.0;22980 B15744.62;23977 B15744.63;29162 B15744.2;33965 B15744.4;29376 B15744\
      .34;34067 B15744.36;35922 B15744.6;40047 B15744.8;31430 B15744.50;34090 B15744.52;38991 \
      B15744.10;40075 B15744.12;39476 B15744.38;40649 B15744.40;44366 B15744.14;44624 B15744.1\
      6;38295 B15744.58;44903 B15744.60;41027 B15744.18;45334 B15744.20;41240 B15744.42;45427 \
      B15744.44;42182 B15744.22;46218 B15744.24;45137 B15744.64;45438 B15744.65;45633 B15744.2\
      6;46234 B15744.28;46384 B15744.66;46445 B15744.48;46488 B15744.30;46568 B15744.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13585 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-93491) 4194304, degreeTerms% "13585 1;1359\
    0 -1;23001 -1;23977 -1;29186 -1;33965 -1;31471 -1;34067 -1;39013 -1;40047 -1;29396 -1;3409\
    0 -1;35941 -1;40075 -1;39495 -1;40649 -1;44383 -1;44624 -1;38327 -1;44903 -1;41011 -1;4533\
    4 -1;45161 -1;45427 -1;45658 -1;46218 -1;41196 -1;45438 -1;42144 -1;46234 -1;46369 -1;4644\
    5 -1;46461 -1;46568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13590 B15744.0;23001 B15744.70;23977 B15744.63;29186 B15744.3;33965 B15744.4;31471 B15744\
      .35;34067 B15744.36;39013 B15744.7;40047 B15744.8;29396 B15744.51;34090 B15744.52;35941 \
      B15744.11;40075 B15744.12;39495 B15744.39;40649 B15744.40;44383 B15744.15;44624 B15744.1\
      6;38327 B15744.59;44903 B15744.60;41011 B15744.19;45334 B15744.20;45161 B15744.43;45427 \
      B15744.44;45658 B15744.23;46218 B15744.24;41196 B15744.55;45438 B15744.65;42144 B15744.2\
      7;46234 B15744.28;46369 B15744.81;46445 B15744.48;46461 B15744.31;46568 B15744.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13585 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1374569) 67108864, degreeTerms% "13585 1;13\
    589 -1;25711 -1;29162 -1;29186 -1;33965 -1;29789 -1;35922 -1;39013 -1;40047 -1;29764 -1;38\
    991 -1;35941 -1;40075 -1;40922 -1;44366 -1;44383 -1;44624 -1;29826 -1;41027 -1;41011 -1;45\
    334 -1;36186 -1;42182 -1;45658 -1;46218 -1;36172 -1;45633 -1;42144 -1;46234 -1;42230 -1;46\
    488 -1;46461 -1;46568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13589 B15744.0;25711 B15744.89;29162 B15744.2;29186 B15744.3;33965 B15744.4;29789 B15744.5;359\
    22 B15744.6;39013 B15744.7;40047 B15744.8;29764 B15744.9;38991 B15744.10;35941 B15744.11;4007\
    5 B15744.12;40922 B15744.76;44366 B15744.14;44383 B15744.15;44624 B15744.16;29826 B15744.77;41\
    027 B15744.18;41011 B15744.19;45334 B15744.20;36186 B15744.21;42182 B15744.22;45658 B15744.23;\
    46218 B15744.24;36172 B15744.25;45633 B15744.26;42144 B15744.27;46234 B15744.28;42230 B15744.7\
    8;46488 B15744.30;46461 B15744.31;46568 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13585 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-307279) 16777216, degreeTerms% "13585 1;13588 -\
    1;26204 -1;29376 -1;31471 -1;34067 -1;29789 -1;35922 -1;39013 -1;40047 -1;37078 -1;39476 -1;39\
    495 -1;40649 -1;40922 -1;44366 -1;44383 -1;44624 -1;33416 -1;41240 -1;45161 -1;45427 -1;36186 \
    -1;42182 -1;45658 -1;46218 -1;41911 -1;46384 -1;46369 -1;46445 -1;42230 -1;46488 -1;46461 -1;4\
    6568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13588 B15744.0;26204 B15744.33;29376 B15744.34;31471 B15744.35;34067 B15744.36;29789 B157\
      44.5;35922 B15744.6;39013 B15744.7;40047 B15744.8;37078 B15744.79;39476 B15744.38;39495 \
      B15744.39;40649 B15744.40;40922 B15744.76;44366 B15744.14;44383 B15744.15;44624 B15744.1\
      6;33416 B15744.41;41240 B15744.42;45161 B15744.43;45427 B15744.44;36186 B15744.21;42182 \
      B15744.22;45658 B15744.23;46218 B15744.24;41911 B15744.45;46384 B15744.66;46369 B15744.8\
      1;46445 B15744.48;42230 B15744.78;46488 B15744.30;46461 B15744.31;46568 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13585 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-5097) 2097152, degreeTerms% "13585 1;13587 \
    -1;26170 -1;31430 -1;29396 -1;34090 -1;29764 -1;38991 -1;35941 -1;40075 -1;37078 -1;39476 \
    -1;39495 -1;40649 -1;40922 -1;44366 -1;44383 -1;44624 -1;33379 -1;45137 -1;41196 -1;45438 \
    -1;36172 -1;45633 -1;42144 -1;46234 -1;41911 -1;46384 -1;46369 -1;46445 -1;42230 -1;46488 \
    -1;46461 -1;46568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13587 B15744.0;26170 B15744.49;31430 B15744.50;29396 B15744.51;34090 B15744.52;29764 B15744.9;\
    38991 B15744.10;35941 B15744.11;40075 B15744.12;37078 B15744.79;39476 B15744.38;39495 B15744.3\
    9;40649 B15744.40;40922 B15744.76;44366 B15744.14;44383 B15744.15;44624 B15744.16;33379 B15744\
    .53;45137 B15744.64;41196 B15744.55;45438 B15744.65;36172 B15744.25;45633 B15744.26;42144 B157\
    44.27;46234 B15744.28;41911 B15744.45;46384 B15744.66;46369 B15744.81;46445 B15744.48;42230 B1\
    5744.78;46488 B15744.30;46461 B15744.31;46568 B15744.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13585 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1293837) 67108864, degreeTerms% "13585 1;13\
    586 -1;26987 -1;38295 -1;38327 -1;44903 -1;29826 -1;41027 -1;41011 -1;45334 -1;33416 -1;41\
    240 -1;45161 -1;45427 -1;36186 -1;42182 -1;45658 -1;46218 -1;33379 -1;45137 -1;41196 -1;45\
    438 -1;36172 -1;45633 -1;42144 -1;46234 -1;41911 -1;46384 -1;46369 -1;46445 -1;42230 -1;46\
    488 -1;46461 -1;46568 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13586 B15744.0;26987 B15744.57;38295 B15744.58;38327 B15744.59;44903 B15744.60;29826 B157\
      44.77;41027 B15744.18;41011 B15744.19;45334 B15744.20;33416 B15744.41;41240 B15744.42;45\
      161 B15744.43;45427 B15744.44;36186 B15744.21;42182 B15744.22;45658 B15744.23;46218 B157\
      44.24;33379 B15744.53;45137 B15744.64;41196 B15744.55;45438 B15744.65;36172 B15744.25;45\
      633 B15744.26;42144 B15744.27;46234 B15744.28;41911 B15744.45;46384 B15744.66;46369 B157\
      44.81;46445 B15744.48;42230 B15744.78;46488 B15744.30;46461 B15744.31;46568 B15744.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13592 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1336127) 33554432, degreeTerms% "13592 1;1\
    3598 -1;22981 -1;23978 -1;29166 -1;33967 -1;29372 -1;34065 -1;35924 -1;40049 -1;31431 -1;3\
    4091 -1;38994 -1;40079 -1;39473 -1;40647 -1;44367 -1;44625 -1;38297 -1;44904 -1;41048 -1;4\
    5335 -1;41221 -1;45425 -1;42203 -1;46221 -1;45142 -1;45452 -1;45673 -1;46255 -1;46383 -1;4\
    6446 -1;46501 -1;46569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13598 B15744.0;22981 B15744.62;23978 B15744.63;29166 B15744.2;33967 B15744.4;29372 B15744\
      .34;34065 B15744.36;35924 B15744.6;40049 B15744.8;31431 B15744.50;34091 B15744.52;38994 \
      B15744.10;40079 B15744.12;39473 B15744.38;40647 B15744.40;44367 B15744.14;44625 B15744.1\
      6;38297 B15744.58;44904 B15744.60;41048 B15744.18;45335 B15744.20;41221 B15744.42;45425 \
      B15744.44;42203 B15744.22;46221 B15744.24;45142 B15744.54;45452 B15744.56;45673 B15744.2\
      6;46255 B15744.28;46383 B15744.88;46446 B15744.48;46501 B15744.30;46569 B15744.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13592 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1339339) 33554432, degreeTerms% "13592 1;1\
    3597 -1;23003 -1;23978 -1;29201 -1;33967 -1;31456 -1;34065 -1;39015 -1;40049 -1;29401 -1;3\
    4091 -1;35958 -1;40079 -1;39494 -1;40647 -1;44385 -1;44625 -1;38331 -1;44904 -1;41063 -1;4\
    5335 -1;45143 -1;45425 -1;45671 -1;46221 -1;41226 -1;45452 -1;42207 -1;46255 -1;46385 -1;4\
    6446 -1;46502 -1;46569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13597 B15744.0;23003 B15744.70;23978 B15744.63;29201 B15744.3;33967 B15744.4;31456 B15744\
      .35;34065 B15744.36;39015 B15744.7;40049 B15744.8;29401 B15744.51;34091 B15744.52;35958 \
      B15744.11;40079 B15744.12;39494 B15744.39;40647 B15744.40;44385 B15744.15;44625 B15744.1\
      6;38331 B15744.59;44904 B15744.60;41063 B15744.19;45335 B15744.20;45143 B15744.71;45425 \
      B15744.44;45671 B15744.23;46221 B15744.24;41226 B15744.55;45452 B15744.56;42207 B15744.2\
      7;46255 B15744.28;46385 B15744.81;46446 B15744.48;46502 B15744.31;46569 B15744.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13592 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1900939) 16777216, degreeTerms% "13592 1;1\
    3596 -1;25724 -1;29166 -1;29201 -1;33967 -1;29807 -1;35924 -1;39015 -1;40049 -1;29809 -1;3\
    8994 -1;35958 -1;40079 -1;40941 -1;44367 -1;44385 -1;44625 -1;29848 -1;41048 -1;41063 -1;4\
    5335 -1;36200 -1;42203 -1;45671 -1;46221 -1;36201 -1;45673 -1;42207 -1;46255 -1;42260 -1;4\
    6501 -1;46502 -1;46569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13596 B15744.0;25724 B15744.1;29166 B15744.2;29201 B15744.3;33967 B15744.4;29807 B15744.5;3592\
    4 B15744.6;39015 B15744.7;40049 B15744.8;29809 B15744.9;38994 B15744.10;35958 B15744.11;40079 \
    B15744.12;40941 B15744.13;44367 B15744.14;44385 B15744.15;44625 B15744.16;29848 B15744.17;4104\
    8 B15744.18;41063 B15744.19;45335 B15744.20;36200 B15744.21;42203 B15744.22;45671 B15744.23;46\
    221 B15744.24;36201 B15744.25;45673 B15744.26;42207 B15744.27;46255 B15744.28;42260 B15744.29;\
    46501 B15744.30;46502 B15744.31;46569 B15744.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13592 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-128573) 2097152, degreeTerms% "13592 1;13595 -\
    1;26183 -1;29372 -1;31456 -1;34065 -1;29807 -1;35924 -1;39015 -1;40049 -1;37060 -1;39473 -1;39\
    494 -1;40647 -1;40941 -1;44367 -1;44385 -1;44625 -1;33388 -1;41221 -1;45143 -1;45425 -1;36200 \
    -1;42203 -1;45671 -1;46221 -1;41909 -1;46383 -1;46385 -1;46446 -1;42260 -1;46501 -1;46502 -1;4\
    6569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13595 B15744.0;26183 B15744.33;29372 B15744.34;31456 B15744.35;34065 B15744.36;29807 B157\
      44.5;35924 B15744.6;39015 B15744.7;40049 B15744.8;37060 B15744.37;39473 B15744.38;39494 \
      B15744.39;40647 B15744.40;40941 B15744.13;44367 B15744.14;44385 B15744.15;44625 B15744.1\
      6;33388 B15744.41;41221 B15744.42;45143 B15744.71;45425 B15744.44;36200 B15744.21;42203 \
      B15744.22;45671 B15744.23;46221 B15744.24;41909 B15744.82;46383 B15744.88;46385 B15744.8\
      1;46446 B15744.48;42260 B15744.29;46501 B15744.30;46502 B15744.31;46569 B15744.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13592 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2228617) 67108864, degreeTerms% "13592 1;1\
    3594 -1;26187 -1;31431 -1;29401 -1;34091 -1;29809 -1;38994 -1;35958 -1;40079 -1;37060 -1;3\
    9473 -1;39494 -1;40647 -1;40941 -1;44367 -1;44385 -1;44625 -1;33389 -1;45142 -1;41226 -1;4\
    5452 -1;36201 -1;45673 -1;42207 -1;46255 -1;41909 -1;46383 -1;46385 -1;46446 -1;42260 -1;4\
    6501 -1;46502 -1;46569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13594 B15744.0;26187 B15744.49;31431 B15744.50;29401 B15744.51;34091 B15744.52;29809 B15744.9;\
    38994 B15744.10;35958 B15744.11;40079 B15744.12;37060 B15744.37;39473 B15744.38;39494 B15744.3\
    9;40647 B15744.40;40941 B15744.13;44367 B15744.14;44385 B15744.15;44625 B15744.16;33389 B15744\
    .53;45142 B15744.54;41226 B15744.55;45452 B15744.56;36201 B15744.25;45673 B15744.26;42207 B157\
    44.27;46255 B15744.28;41909 B15744.82;46383 B15744.88;46385 B15744.81;46446 B15744.48;42260 B1\
    5744.29;46501 B15744.30;46502 B15744.31;46569 B15744.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13592 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (930687) 67108864, degreeTerms% "13592 1;13593 -\
    1;26990 -1;38297 -1;38331 -1;44904 -1;29848 -1;41048 -1;41063 -1;45335 -1;33388 -1;41221 -1;45\
    143 -1;45425 -1;36200 -1;42203 -1;45671 -1;46221 -1;33389 -1;45142 -1;41226 -1;45452 -1;36201 \
    -1;45673 -1;42207 -1;46255 -1;41909 -1;46383 -1;46385 -1;46446 -1;42260 -1;46501 -1;46502 -1;4\
    6569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13593 B15744.0;26990 B15744.57;38297 B15744.58;38331 B15744.59;44904 B15744.60;29848 B157\
      44.17;41048 B15744.18;41063 B15744.19;45335 B15744.20;33388 B15744.41;41221 B15744.42;45\
      143 B15744.71;45425 B15744.44;36200 B15744.21;42203 B15744.22;45671 B15744.23;46221 B157\
      44.24;33389 B15744.53;45142 B15744.54;41226 B15744.55;45452 B15744.56;36201 B15744.25;45\
      673 B15744.26;42207 B15744.27;46255 B15744.28;41909 B15744.82;46383 B15744.88;46385 B157\
      44.81;46446 B15744.48;42260 B15744.29;46501 B15744.30;46502 B15744.31;46569 B15744.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15840
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15856


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13599 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (77565) 67108864, degreeTerms% "13599 1;1360\
    5 -1;23004 -1;23979 -1;29182 -1;33968 -1;29392 -1;34094 -1;35936 -1;40080 -1;31472 -1;3410\
    3 -1;39022 -1;40089 -1;39504 -1;40652 -1;44387 -1;44629 -1;38338 -1;44922 -1;41004 -1;4534\
    3 -1;41186 -1;45431 -1;42132 -1;46225 -1;45169 -1;45454 -1;45655 -1;46247 -1;46364 -1;4644\
    7 -1;46451 -1;46570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13605 B15744.0;23004 B15744.62;23979 B15744.63;29182 B15744.2;33968 B15744.4;29392 B15744\
      .34;34094 B15744.36;35936 B15744.6;40080 B15744.8;31472 B15744.50;34103 B15744.52;39022 \
      B15744.10;40089 B15744.12;39504 B15744.38;40652 B15744.40;44387 B15744.14;44629 B15744.1\
      6;38338 B15744.58;44922 B15744.60;41004 B15744.18;45343 B15744.20;41186 B15744.42;45431 \
      B15744.44;42132 B15744.22;46225 B15744.24;45169 B15744.64;45454 B15744.65;45655 B15744.2\
      6;46247 B15744.28;46364 B15744.88;46447 B15744.48;46451 B15744.30;46570 B15744.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13599 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-140417) 33554432, degreeTerms% "13599 1;13604 -\
    1;23007 -1;23979 -1;29188 -1;33968 -1;31445 -1;34094 -1;39017 -1;40080 -1;29412 -1;34103 -1;35\
    947 -1;40089 -1;39511 -1;40652 -1;44391 -1;44629 -1;38347 -1;44922 -1;41025 -1;45343 -1;45128 \
    -1;45431 -1;45625 -1;46225 -1;41258 -1;45454 -1;42178 -1;46247 -1;46379 -1;46447 -1;46483 -1;4\
    6570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13604 B15744.0;23007 B15744.70;23979 B15744.63;29188 B15744.3;33968 B15744.4;31445 B15744\
      .35;34094 B15744.36;39017 B15744.7;40080 B15744.8;29412 B15744.51;34103 B15744.52;35947 \
      B15744.11;40089 B15744.12;39511 B15744.39;40652 B15744.40;44391 B15744.15;44629 B15744.1\
      6;38347 B15744.59;44922 B15744.60;41025 B15744.19;45343 B15744.20;45128 B15744.43;45431 \
      B15744.44;45625 B15744.23;46225 B15744.24;41258 B15744.55;45454 B15744.65;42178 B15744.2\
      7;46247 B15744.28;46379 B15744.47;46447 B15744.48;46483 B15744.31;46570 B15744.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13599 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-18325) 2097152, degreeTerms% "13599 1;1360\
    3 -1;25705 -1;29182 -1;29188 -1;33968 -1;29754 -1;35936 -1;39017 -1;40080 -1;29784 -1;3902\
    2 -1;35947 -1;40089 -1;40911 -1;44387 -1;44391 -1;44629 -1;29820 -1;41004 -1;41025 -1;4534\
    3 -1;36165 -1;42132 -1;45625 -1;46225 -1;36182 -1;45655 -1;42178 -1;46247 -1;42223 -1;4645\
    1 -1;46483 -1;46570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13603 B15744.0;25705 B15744.1;29182 B15744.2;29188 B15744.3;33968 B15744.4;29754 B15744.5;3593\
    6 B15744.6;39017 B15744.7;40080 B15744.8;29784 B15744.9;39022 B15744.10;35947 B15744.11;40089 \
    B15744.12;40911 B15744.13;44387 B15744.14;44391 B15744.15;44629 B15744.16;29820 B15744.17;4100\
    4 B15744.18;41025 B15744.19;45343 B15744.20;36165 B15744.21;42132 B15744.22;45625 B15744.23;46\
    225 B15744.24;36182 B15744.25;45655 B15744.26;42178 B15744.27;46247 B15744.28;42223 B15744.29;\
    46451 B15744.30;46483 B15744.31;46570 B15744.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13599 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4253) 2097152, degreeTerms% "13599 1;13602 \
    -1;26161 -1;29392 -1;31445 -1;34094 -1;29754 -1;35936 -1;39017 -1;40080 -1;37071 -1;39504 \
    -1;39511 -1;40652 -1;40911 -1;44387 -1;44391 -1;44629 -1;33374 -1;41186 -1;45128 -1;45431 \
    -1;36165 -1;42132 -1;45625 -1;46225 -1;41914 -1;46364 -1;46379 -1;46447 -1;42223 -1;46451 \
    -1;46483 -1;46570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13602 B15744.0;26161 B15744.33;29392 B15744.34;31445 B15744.35;34094 B15744.36;29754 B157\
      44.5;35936 B15744.6;39017 B15744.7;40080 B15744.8;37071 B15744.37;39504 B15744.38;39511 \
      B15744.39;40652 B15744.40;40911 B15744.13;44387 B15744.14;44391 B15744.15;44629 B15744.1\
      6;33374 B15744.41;41186 B15744.42;45128 B15744.43;45431 B15744.44;36165 B15744.21;42132 \
      B15744.22;45625 B15744.23;46225 B15744.24;41914 B15744.67;46364 B15744.88;46379 B15744.4\
      7;46447 B15744.48;42223 B15744.29;46451 B15744.30;46483 B15744.31;46570 B15744.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13599 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-212575) 33554432, degreeTerms% "13599 1;13601 -\
    1;26213 -1;31472 -1;29412 -1;34103 -1;29784 -1;39022 -1;35947 -1;40089 -1;37071 -1;39504 -1;39\
    511 -1;40652 -1;40911 -1;44387 -1;44391 -1;44629 -1;33434 -1;45169 -1;41258 -1;45454 -1;36182 \
    -1;45655 -1;42178 -1;46247 -1;41914 -1;46364 -1;46379 -1;46447 -1;42223 -1;46451 -1;46483 -1;4\
    6570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13601 B15744.0;26213 B15744.49;31472 B15744.50;29412 B15744.51;34103 B15744.52;29784 B15744.9;\
    39022 B15744.10;35947 B15744.11;40089 B15744.12;37071 B15744.37;39504 B15744.38;39511 B15744.3\
    9;40652 B15744.40;40911 B15744.13;44387 B15744.14;44391 B15744.15;44629 B15744.16;33434 B15744\
    .53;45169 B15744.64;41258 B15744.55;45454 B15744.65;36182 B15744.25;45655 B15744.26;42178 B157\
    44.27;46247 B15744.28;41914 B15744.67;46364 B15744.88;46379 B15744.47;46447 B15744.48;42223 B1\
    5744.29;46451 B15744.30;46483 B15744.31;46570 B15744.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13599 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-277401) 16777216, degreeTerms% "13599 1;13600 -\
    1;26998 -1;38338 -1;38347 -1;44922 -1;29820 -1;41004 -1;41025 -1;45343 -1;33374 -1;41186 -1;45\
    128 -1;45431 -1;36165 -1;42132 -1;45625 -1;46225 -1;33434 -1;45169 -1;41258 -1;45454 -1;36182 \
    -1;45655 -1;42178 -1;46247 -1;41914 -1;46364 -1;46379 -1;46447 -1;42223 -1;46451 -1;46483 -1;4\
    6570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13600 B15744.0;26998 B15744.57;38338 B15744.58;38347 B15744.59;44922 B15744.60;29820 B157\
      44.17;41004 B15744.18;41025 B15744.19;45343 B15744.20;33374 B15744.41;41186 B15744.42;45\
      128 B15744.43;45431 B15744.44;36165 B15744.21;42132 B15744.22;45625 B15744.23;46225 B157\
      44.24;33434 B15744.53;45169 B15744.64;41258 B15744.55;45454 B15744.65;36182 B15744.25;45\
      655 B15744.26;42178 B15744.27;46247 B15744.28;41914 B15744.67;46364 B15744.88;46379 B157\
      44.47;46447 B15744.48;42223 B15744.29;46451 B15744.30;46483 B15744.31;46570 B15744.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13606 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (196603) 16777216, degreeTerms% "13606 1;1361\
    0 -1;23005 -1;23980 -1;29183 -1;33969 -1;29397 -1;34097 -2;35938 -1;40082 -2;31451 -1;3901\
    8 -1;39506 -1;40654 -1;44388 -1;44630 -1;38340 -1;44923 -1;41006 -1;45344 -1;41195 -1;4543\
    6 -2;42136 -1;46228 -2;45136 -1;45628 -1;46366 -1;46448 -1;46454 -1;46571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13610 B15744.61;23005 B15744.62;23980 B15744.63;29183 B15744.2;33969 B15744.4;29397 B15744.34;\
    34097 B15744.36;35938 B15744.6;40082 B15744.8;31451 B15744.50;34097 B15744.52;39018 B15744.10;\
    40082 B15744.12;39506 B15744.38;40654 B15744.40;44388 B15744.14;44630 B15744.16;38340 B15744.5\
    8;44923 B15744.60;41006 B15744.18;45344 B15744.20;41195 B15744.42;45436 B15744.44;42136 B15744\
    .22;46228 B15744.24;45136 B15744.64;45436 B15744.65;45628 B15744.26;46228 B15744.28;46366 B157\
    44.66;46448 B15744.48;46454 B15744.30;46571 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13606 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (196603) 16777216, degreeTerms% "13606 1;1361\
    0 -1;23005 -1;23980 -1;29183 -1;33969 -1;31451 -1;34097 -2;39018 -1;40082 -2;29397 -1;3593\
    8 -1;39506 -1;40654 -1;44388 -1;44630 -1;38340 -1;44923 -1;41006 -1;45344 -1;45136 -1;4543\
    6 -2;45628 -1;46228 -2;41195 -1;42136 -1;46366 -1;46448 -1;46454 -1;46571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13610 B15744.61;23005 B15744.62;23980 B15744.63;29183 B15744.2;33969 B15744.4;29397 B15744.34;\
    34097 B15744.36;35938 B15744.6;40082 B15744.8;31451 B15744.50;34097 B15744.52;39018 B15744.10;\
    40082 B15744.12;39506 B15744.38;40654 B15744.40;44388 B15744.14;44630 B15744.16;38340 B15744.5\
    8;44923 B15744.60;41006 B15744.18;45344 B15744.20;41195 B15744.42;45436 B15744.44;42136 B15744\
    .22;46228 B15744.24;45136 B15744.64;45436 B15744.65;45628 B15744.26;46228 B15744.28;46366 B157\
    44.66;46448 B15744.48;46454 B15744.30;46571 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13606 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1042387) 33554432, degreeTerms% "13606 1;13609 \
    -1;25706 -1;29183 -2;33969 -1;29757 -2;35938 -2;39018 -2;40082 -2;40912 -1;44388 -2;44630 -1;2\
    9821 -1;41006 -2;45344 -1;36167 -2;42136 -2;45628 -2;46228 -2;42224 -1;46454 -2;46571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13609 B15744.0;25706 B15744.1;29183 B15744.2;29183 B15744.3;33969 B15744.4;29757 B15744.5;3593\
    8 B15744.6;39018 B15744.7;40082 B15744.8;29757 B15744.9;39018 B15744.10;35938 B15744.11;40082 \
    B15744.12;40912 B15744.13;44388 B15744.14;44388 B15744.15;44630 B15744.16;29821 B15744.17;4100\
    6 B15744.18;41006 B15744.19;45344 B15744.20;36167 B15744.21;42136 B15744.22;45628 B15744.23;46\
    228 B15744.24;36167 B15744.25;45628 B15744.26;42136 B15744.27;46228 B15744.28;42224 B15744.29;\
    46454 B15744.30;46454 B15744.31;46571 B15744.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13606 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (453577) 33554432, degreeTerms% "13606 1;1360\
    8 -1;26169 -1;29397 -1;31451 -1;34097 -1;29757 -1;35938 -1;39018 -1;40082 -1;37073 -1;3950\
    6 -2;40654 -1;40912 -1;44388 -2;44630 -1;33382 -1;41195 -1;45136 -1;45436 -1;36167 -1;4213\
    6 -1;45628 -1;46228 -1;41915 -1;46366 -2;46448 -1;42224 -1;46454 -2;46571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13608 B15744.61;26169 B15744.33;29397 B15744.34;31451 B15744.35;34097 B15744.36;29757 B15\
      744.5;35938 B15744.6;39018 B15744.7;40082 B15744.8;37073 B15744.37;39506 B15744.38;3950\
      6 B15744.39;40654 B15744.40;40912 B15744.13;44388 B15744.14;44388 B15744.15;44630 B15744\
      .16;33382 B15744.41;41195 B15744.42;45136 B15744.43;45436 B15744.44;36167 B15744.21;4213\
      6 B15744.22;45628 B15744.23;46228 B15744.24;41915 B15744.67;46366 B15744.66;46366 B15744\
      .47;46448 B15744.48;42224 B15744.29;46454 B15744.30;46454 B15744.31;46571 B15744.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13606 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (453577) 33554432, degreeTerms% "13606 1;13608 -\
    1;26169 -1;31451 -1;29397 -1;34097 -1;29757 -1;39018 -1;35938 -1;40082 -1;37073 -1;39506 -2;40\
    654 -1;40912 -1;44388 -2;44630 -1;33382 -1;45136 -1;41195 -1;45436 -1;36167 -1;45628 -1;42136 \
    -1;46228 -1;41915 -1;46366 -2;46448 -1;42224 -1;46454 -2;46571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13608 B15744.61;26169 B15744.33;29397 B15744.34;31451 B15744.35;34097 B15744.36;29757 B15\
      744.5;35938 B15744.6;39018 B15744.7;40082 B15744.8;37073 B15744.37;39506 B15744.38;3950\
      6 B15744.39;40654 B15744.40;40912 B15744.13;44388 B15744.14;44388 B15744.15;44630 B15744\
      .16;33382 B15744.41;41195 B15744.42;45136 B15744.43;45436 B15744.44;36167 B15744.21;4213\
      6 B15744.22;45628 B15744.23;46228 B15744.24;41915 B15744.67;46366 B15744.66;46366 B15744\
      .47;46448 B15744.48;42224 B15744.29;46454 B15744.30;46454 B15744.31;46571 B15744.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13606 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-100983) 1048576, degreeTerms% "13606 1;13607 -\
    1;26999 -1;38340 -2;44923 -1;29821 -1;41006 -2;45344 -1;33382 -2;41195 -2;45136 -2;45436 -2;36\
    167 -2;42136 -2;45628 -2;46228 -2;41915 -1;46366 -2;46448 -1;42224 -1;46454 -2;46571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13607 B15744.0;26999 B15744.57;38340 B15744.58;38340 B15744.59;44923 B15744.60;29821 B157\
      44.17;41006 B15744.18;41006 B15744.19;45344 B15744.20;33382 B15744.41;41195 B15744.42;45\
      136 B15744.43;45436 B15744.44;36167 B15744.21;42136 B15744.22;45628 B15744.23;46228 B157\
      44.24;33382 B15744.53;45136 B15744.64;41195 B15744.55;45436 B15744.65;36167 B15744.25;45\
      628 B15744.26;42136 B15744.27;46228 B15744.28;41915 B15744.67;46366 B15744.66;46366 B157\
      44.47;46448 B15744.48;42224 B15744.29;46454 B15744.30;46454 B15744.31;46571 B15744.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13611 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-148331) 67108864, degreeTerms% "13611 1;13\
    617 -1;23006 -1;23981 -1;29187 -1;33971 -1;29393 -1;34095 -1;35940 -1;40084 -1;31457 -1;34\
    100 -1;39024 -1;40091 -1;39500 -1;40651 -1;44389 -1;44633 -1;38342 -1;44924 -1;41014 -1;45\
    345 -1;41189 -1;45434 -1;42139 -1;46231 -1;45148 -1;45451 -1;45657 -1;46249 -1;46366 -1;46\
    449 -1;46457 -1;46572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13617 B15744.0;23006 B15744.62;23981 B15744.63;29187 B15744.2;33971 B15744.4;29393 B15744\
      .34;34095 B15744.36;35940 B15744.6;40084 B15744.8;31457 B15744.50;34100 B15744.52;39024 \
      B15744.10;40091 B15744.12;39500 B15744.38;40651 B15744.40;44389 B15744.14;44633 B15744.1\
      6;38342 B15744.58;44924 B15744.60;41014 B15744.18;45345 B15744.20;41189 B15744.42;45434 \
      B15744.44;42139 B15744.22;46231 B15744.24;45148 B15744.54;45451 B15744.65;45657 B15744.2\
      6;46249 B15744.28;46366 B15744.88;46449 B15744.48;46457 B15744.30;46572 B15744.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13611 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1211043) 67108864, degreeTerms% "13611 1;1\
    3616 -1;23008 -1;23981 -1;29192 -1;33971 -1;31446 -1;34095 -1;39020 -1;40084 -1;29402 -1;3\
    4100 -1;35950 -1;40091 -1;39502 -1;40651 -1;44393 -1;44633 -1;38349 -1;44924 -1;41033 -1;4\
    5345 -1;45131 -1;45434 -1;45630 -1;46231 -1;41225 -1;45451 -1;42181 -1;46249 -1;46381 -1;4\
    6449 -1;46485 -1;46572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13616 B15744.0;23008 B15744.70;23981 B15744.63;29192 B15744.3;33971 B15744.4;31446 B15744\
      .35;34095 B15744.36;39020 B15744.7;40084 B15744.8;29402 B15744.51;34100 B15744.52;35950 \
      B15744.11;40091 B15744.12;39502 B15744.39;40651 B15744.40;44393 B15744.15;44633 B15744.1\
      6;38349 B15744.59;44924 B15744.60;41033 B15744.19;45345 B15744.20;45131 B15744.43;45434 \
      B15744.44;45630 B15744.23;46231 B15744.24;41225 B15744.55;45451 B15744.65;42181 B15744.2\
      7;46249 B15744.28;46381 B15744.81;46449 B15744.48;46485 B15744.31;46572 B15744.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13611 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-30509) 8388608, degreeTerms% "13611 1;1361\
    5 -1;25712 -1;29187 -1;29192 -1;33971 -1;29760 -1;35940 -1;39020 -1;40084 -1;29787 -1;3902\
    4 -1;35950 -1;40091 -1;40916 -1;44389 -1;44393 -1;44633 -1;29828 -1;41014 -1;41033 -1;4534\
    5 -1;36169 -1;42139 -1;45630 -1;46231 -1;36184 -1;45657 -1;42181 -1;46249 -1;42231 -1;4645\
    7 -1;46485 -1;46572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13615 B15744.0;25712 B15744.1;29187 B15744.2;29192 B15744.3;33971 B15744.4;29760 B15744.5;3594\
    0 B15744.6;39020 B15744.7;40084 B15744.8;29787 B15744.9;39024 B15744.10;35950 B15744.11;40091 \
    B15744.12;40916 B15744.13;44389 B15744.14;44393 B15744.15;44633 B15744.16;29828 B15744.17;4101\
    4 B15744.18;41033 B15744.19;45345 B15744.20;36169 B15744.21;42139 B15744.22;45630 B15744.23;46\
    231 B15744.24;36184 B15744.25;45657 B15744.26;42181 B15744.27;46249 B15744.28;42231 B15744.29;\
    46457 B15744.30;46485 B15744.31;46572 B15744.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13611 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-492259) 33554432, degreeTerms% "13611 1;13\
    614 -1;26163 -1;29393 -1;31446 -1;34095 -1;29760 -1;35940 -1;39020 -1;40084 -1;37057 -1;39\
    500 -1;39502 -1;40651 -1;40916 -1;44389 -1;44393 -1;44633 -1;33375 -1;41189 -1;45131 -1;45\
    434 -1;36169 -1;42139 -1;45630 -1;46231 -1;41915 -1;46366 -1;46381 -1;46449 -1;42231 -1;46\
    457 -1;46485 -1;46572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13614 B15744.0;26163 B15744.33;29393 B15744.34;31446 B15744.35;34095 B15744.36;29760 B157\
      44.5;35940 B15744.6;39020 B15744.7;40084 B15744.8;37057 B15744.37;39500 B15744.38;39502 \
      B15744.39;40651 B15744.40;40916 B15744.13;44389 B15744.14;44393 B15744.15;44633 B15744.1\
      6;33375 B15744.41;41189 B15744.42;45131 B15744.43;45434 B15744.44;36169 B15744.21;42139 \
      B15744.22;45630 B15744.23;46231 B15744.24;41915 B15744.45;46366 B15744.88;46381 B15744.8\
      1;46449 B15744.48;42231 B15744.29;46457 B15744.30;46485 B15744.31;46572 B15744.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15856
end
end
end
