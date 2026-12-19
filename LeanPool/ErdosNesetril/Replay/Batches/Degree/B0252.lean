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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows15936
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask05941
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P076
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P062

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/


@[expose] public section

/- ENReplay.Batches.Degree.B0252 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16128


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13895 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-235025) 16777216, degreeTerms% "13895 1;13898 -\
    1;26272 -1;29436 -1;31841 -1;34220 -1;29985 -1;35976 -1;39837 -1;40223 -1;37177 -1;39618 -1;40\
    059 -1;40703 -1;41536 -1;44483 -1;44612 -1;44690 -1;33739 -1;41340 -1;45241 -1;45506 -1;36453 \
    -1;42448 -1;45767 -1;46290 -1;42268 -1;46483 -1;46609 -1;46702 -1;43126 -1;46872 -1;46936 -1;4\
    7024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13898 B16128.0;26272 B16128.1;29436 B16128.2;31841 B16128.3;34220 B16128.4;29985 B16128.5;3597\
    6 B16128.6;39837 B16128.7;40223 B16128.8;37177 B16128.9;39618 B16128.10;40059 B16128.11;40703 \
    B16128.12;41536 B16128.13;44483 B16128.14;44612 B16128.15;44690 B16128.16;33739 B16128.17;4134\
    0 B16128.18;45241 B16128.19;45506 B16128.20;36453 B16128.21;42448 B16128.22;45767 B16128.23;46\
    290 B16128.24;42268 B16128.25;46483 B16128.26;46609 B16128.27;46702 B16128.28;43126 B16128.29;\
    46872 B16128.30;46936 B16128.31;47024 B16128.32"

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

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-235025) 16777216, degreeTerms% "13895 1;13898 -\
    1;26272 -1;29436 -1;31841 -1;34220 -1;29985 -1;35976 -1;39837 -1;40223 -1;37177 -1;39618 -1;40\
    059 -1;40703 -1;41536 -1;44483 -1;44612 -1;44690 -1;33739 -1;41340 -1;45241 -1;45506 -1;36453 \
    -1;42448 -1;45767 -1;46290 -1;42268 -1;46483 -1;46609 -1;46702 -1;43126 -1;46872 -1;46936 -1;4\
    7024 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13895 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (329027) 67108864, degreeTerms% "13895 1;1389\
    7 -1;30324 -1;31541 -1;31914 -1;34460 -1;37177 -2;39618 -2;40059 -2;40703 -2;41536 -1;4448\
    3 -1;44612 -1;44690 -1;39925 -1;45625 -1;45774 -1;45895 -1;42268 -2;46483 -2;46609 -2;4670\
    2 -2;43126 -1;46872 -1;46936 -1;47024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13897 B16128.33;30324 B16128.34;31541 B16128.35;31914 B16128.36;34460 B16128.37;37177 B16\
      128.9;39618 B16128.10;40059 B16128.11;40703 B16128.12;37177 B16128.38;39618 B16128.39;40\
      059 B16128.40;40703 B16128.41;41536 B16128.13;44483 B16128.14;44612 B16128.15;44690 B161\
      28.16;39925 B16128.42;45625 B16128.43;45774 B16128.44;45895 B16128.45;42268 B16128.25;46\
      483 B16128.26;46609 B16128.27;46702 B16128.28;42268 B16128.46;46483 B16128.47;46609 B161\
      28.48;46702 B16128.49;43126 B16128.29;46872 B16128.30;46936 B16128.31;47024 B16128.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13895 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-381801) 16777216, degreeTerms% "13895 1;13896 -\
    1;31016 -1;38415 -1;43965 -1;44986 -1;33739 -2;41340 -2;45241 -2;45506 -2;36453 -1;42448 -1;45\
    767 -1;46290 -1;39925 -1;45625 -1;45774 -1;45895 -1;42268 -2;46483 -2;46609 -2;46702 -2;43126 \
    -1;46872 -1;46936 -1;47024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13896 B16128.33;31016 B16128.50;38415 B16128.51;43965 B16128.52;44986 B16128.53;33739 B16128.1\
    7;41340 B16128.18;45241 B16128.19;45506 B16128.20;33739 B16128.54;41340 B16128.55;45241 B16128\
    .56;45506 B16128.57;36453 B16128.21;42448 B16128.22;45767 B16128.23;46290 B16128.24;39925 B161\
    28.42;45625 B16128.43;45774 B16128.44;45895 B16128.45;42268 B16128.25;46483 B16128.26;46609 B1\
    6128.27;46702 B16128.28;42268 B16128.46;46483 B16128.47;46609 B16128.48;46702 B16128.49;43126 \
    B16128.29;46872 B16128.30;46936 B16128.31;47024 B16128.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13901 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-53545) 4194304, degreeTerms% "13901 1;1390\
    6 -1;23088 -1;24027 -1;29437 -2;34222 -2;35971 -1;40224 -1;31543 -1;34463 -1;39621 -2;4070\
    5 -2;44485 -1;44691 -1;38397 -1;44968 -1;41329 -2;45496 -2;42441 -1;46282 -1;45626 -1;4589\
    7 -1;46484 -2;46703 -2;46873 -1;47025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13906 B16128.33;23088 B16128.58;24027 B16128.59;29437 B16128.2;34222 B16128.4;29437 B16128.60;\
    34222 B16128.61;35971 B16128.6;40224 B16128.8;31543 B16128.35;34463 B16128.37;39621 B16128.10;\
    40705 B16128.12;39621 B16128.39;40705 B16128.41;44485 B16128.14;44691 B16128.16;38397 B16128.5\
    1;44968 B16128.53;41329 B16128.18;45496 B16128.20;41329 B16128.55;45496 B16128.57;42441 B16128\
    .22;46282 B16128.24;45626 B16128.43;45897 B16128.45;46484 B16128.26;46703 B16128.28;46484 B161\
    28.47;46703 B16128.49;46873 B16128.30;47025 B16128.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13901 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-156211) 33554432, degreeTerms% "13901 1;13905 -\
    1;23360 -1;24027 -1;31842 -2;34222 -2;39838 -1;40224 -1;31916 -1;34463 -1;40061 -2;40705 -2;44\
    613 -1;44691 -1;43951 -1;44968 -1;45235 -2;45496 -2;45764 -1;46282 -1;45776 -1;45897 -1;46611 \
    -2;46703 -2;46937 -1;47025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13905 B16128.33;23360 B16128.62;24027 B16128.59;31842 B16128.3;34222 B16128.4;31842 B16128.63;\
    34222 B16128.61;39838 B16128.7;40224 B16128.8;31916 B16128.36;34463 B16128.37;40061 B16128.11;\
    40705 B16128.12;40061 B16128.40;40705 B16128.41;44613 B16128.15;44691 B16128.16;43951 B16128.5\
    2;44968 B16128.53;45235 B16128.19;45496 B16128.20;45235 B16128.56;45496 B16128.57;45764 B16128\
    .23;46282 B16128.24;45776 B16128.64;45897 B16128.45;46611 B16128.27;46703 B16128.28;46611 B161\
    28.48;46703 B16128.49;46937 B16128.31;47025 B16128.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13901 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (288679) 16777216, degreeTerms% "13901 1;1390\
    4 -1;26268 -1;29437 -1;31842 -1;34222 -1;29983 -1;35971 -1;39838 -1;40224 -1;37181 -1;3962\
    1 -1;40061 -1;40705 -1;41538 -1;44485 -1;44613 -1;44691 -1;33718 -1;41329 -1;45235 -1;4549\
    6 -1;36449 -1;42441 -1;45764 -1;46282 -1;42256 -1;46484 -1;46611 -1;46703 -1;43122 -1;4687\
    3 -1;46937 -1;47025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13904 B16128.0;26268 B16128.1;29437 B16128.2;31842 B16128.3;34222 B16128.4;29983 B16128.5;3597\
    1 B16128.6;39838 B16128.7;40224 B16128.8;37181 B16128.9;39621 B16128.10;40061 B16128.11;40705 \
    B16128.12;41538 B16128.13;44485 B16128.14;44613 B16128.15;44691 B16128.16;33718 B16128.17;4132\
    9 B16128.18;45235 B16128.19;45496 B16128.20;36449 B16128.21;42441 B16128.22;45764 B16128.23;46\
    282 B16128.24;42256 B16128.25;46484 B16128.26;46611 B16128.27;46703 B16128.28;43122 B16128.29;\
    46873 B16128.30;46937 B16128.31;47025 B16128.32"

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

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (288679) 16777216, degreeTerms% "13901 1;1390\
    4 -1;26268 -1;29437 -1;31842 -1;34222 -1;29983 -1;35971 -1;39838 -1;40224 -1;37181 -1;3962\
    1 -1;40061 -1;40705 -1;41538 -1;44485 -1;44613 -1;44691 -1;33718 -1;41329 -1;45235 -1;4549\
    6 -1;36449 -1;42441 -1;45764 -1;46282 -1;42256 -1;46484 -1;46611 -1;46703 -1;43122 -1;4687\
    3 -1;46937 -1;47025 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13901 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-208601) 33554432, degreeTerms% "13901 1;13903 -\
    1;30328 -1;31543 -1;31916 -1;34463 -1;37181 -2;39621 -2;40061 -2;40705 -2;41538 -1;44485 -1;44\
    613 -1;44691 -1;39896 -1;45626 -1;45776 -1;45897 -1;42256 -2;46484 -2;46611 -2;46703 -2;43122 \
    -1;46873 -1;46937 -1;47025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13903 B16128.33;30328 B16128.34;31543 B16128.35;31916 B16128.36;34463 B16128.37;37181 B16\
      128.9;39621 B16128.10;40061 B16128.11;40705 B16128.12;37181 B16128.38;39621 B16128.39;40\
      061 B16128.40;40705 B16128.41;41538 B16128.13;44485 B16128.14;44613 B16128.15;44691 B161\
      28.16;39896 B16128.42;45626 B16128.43;45776 B16128.64;45897 B16128.45;42256 B16128.25;46\
      484 B16128.26;46611 B16128.27;46703 B16128.28;42256 B16128.46;46484 B16128.47;46611 B161\
      28.48;46703 B16128.49;43122 B16128.29;46873 B16128.30;46937 B16128.31;47025 B16128.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13901 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-683003) 67108864, degreeTerms% "13901 1;13902 -\
    1;30982 -1;38397 -1;43951 -1;44968 -1;33718 -2;41329 -2;45235 -2;45496 -2;36449 -1;42441 -1;45\
    764 -1;46282 -1;39896 -1;45626 -1;45776 -1;45897 -1;42256 -2;46484 -2;46611 -2;46703 -2;43122 \
    -1;46873 -1;46937 -1;47025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13902 B16128.33;30982 B16128.50;38397 B16128.51;43951 B16128.52;44968 B16128.53;33718 B16128.1\
    7;41329 B16128.18;45235 B16128.19;45496 B16128.20;33718 B16128.54;41329 B16128.55;45235 B16128\
    .56;45496 B16128.57;36449 B16128.21;42441 B16128.22;45764 B16128.23;46282 B16128.24;39896 B161\
    28.42;45626 B16128.43;45776 B16128.64;45897 B16128.45;42256 B16128.25;46484 B16128.26;46611 B1\
    6128.27;46703 B16128.28;42256 B16128.46;46484 B16128.47;46611 B16128.48;46703 B16128.49;43122 \
    B16128.29;46873 B16128.30;46937 B16128.31;47025 B16128.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13907 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-570927) 67108864, degreeTerms% "13907 1;13\
    913 -1;23090 -1;24028 -1;29439 -1;34223 -1;29443 -1;34224 -1;35979 -1;40225 -1;31547 -1;34\
    464 -1;39622 -1;40706 -1;39623 -1;40707 -1;44486 -1;44692 -1;38420 -1;44988 -1;41295 -1;45\
    508 -1;41341 -1;45511 -1;42429 -1;46293 -1;45633 -1;45899 -1;46487 -1;46708 -1;46488 -1;46\
    709 -1;46876 -1;47026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13913 B16128.33;23090 B16128.58;24028 B16128.59;29439 B16128.2;34223 B16128.4;29443 B16128.60;\
    34224 B16128.61;35979 B16128.6;40225 B16128.8;31547 B16128.35;34464 B16128.37;39622 B16128.10;\
    40706 B16128.12;39623 B16128.39;40707 B16128.41;44486 B16128.14;44692 B16128.16;38420 B16128.5\
    1;44988 B16128.53;41295 B16128.18;45508 B16128.20;41341 B16128.55;45511 B16128.57;42429 B16128\
    .22;46293 B16128.24;45633 B16128.43;45899 B16128.45;46487 B16128.26;46708 B16128.28;46488 B161\
    28.47;46709 B16128.49;46876 B16128.30;47026 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13907 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-171797) 33554432, degreeTerms% "13907 1;13\
    912 -1;23334 -1;24028 -1;31778 -1;34223 -1;31789 -1;34224 -1;39830 -1;40225 -1;31901 -1;34\
    464 -1;40009 -1;40706 -1;40021 -1;40707 -1;44604 -1;44692 -1;43937 -1;44988 -1;45201 -1;45\
    508 -1;45242 -1;45511 -1;45753 -1;46293 -1;45778 -1;45899 -1;46613 -1;46708 -1;46614 -1;46\
    709 -1;46938 -1;47026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13912 B16128.33;23334 B16128.62;24028 B16128.59;31778 B16128.3;34223 B16128.4;31789 B1612\
      8.63;34224 B16128.61;39830 B16128.65;40225 B16128.8;31901 B16128.36;34464 B16128.37;4000\
      9 B16128.11;40706 B16128.12;40021 B16128.40;40707 B16128.41;44604 B16128.66;44692 B16128\
      .16;43937 B16128.52;44988 B16128.53;45201 B16128.19;45508 B16128.20;45242 B16128.56;4551\
      1 B16128.57;45753 B16128.23;46293 B16128.24;45778 B16128.44;45899 B16128.45;46613 B16128\
      .27;46708 B16128.28;46614 B16128.48;46709 B16128.49;46938 B16128.31;47026 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13907 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-302301) 67108864, degreeTerms% "13907 1;13\
    911 -1;26242 -1;29439 -1;31778 -1;34223 -1;29968 -1;35979 -1;39830 -1;40225 -1;37153 -1;39\
    622 -1;40009 -1;40706 -1;41526 -1;44486 -1;44604 -1;44692 -1;33703 -1;41295 -1;45201 -1;45\
    508 -1;36446 -1;42429 -1;45753 -1;46293 -1;42249 -1;46487 -1;46613 -1;46708 -1;43118 -1;46\
    876 -1;46938 -1;47026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13911 B16128.33;26242 B16128.1;29439 B16128.2;31778 B16128.3;34223 B16128.4;29968 B16128.5;359\
    79 B16128.6;39830 B16128.65;40225 B16128.8;37153 B16128.9;39622 B16128.10;40009 B16128.11;4070\
    6 B16128.12;41526 B16128.13;44486 B16128.14;44604 B16128.66;44692 B16128.16;33703 B16128.17;41\
    295 B16128.18;45201 B16128.19;45508 B16128.20;36446 B16128.21;42429 B16128.22;45753 B16128.23;\
    46293 B16128.24;42249 B16128.25;46487 B16128.26;46613 B16128.27;46708 B16128.28;43118 B16128.2\
    9;46876 B16128.30;46938 B16128.31;47026 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13907 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2885921) 67108864, degreeTerms% "13907 1;1\
    3910 -1;26273 -1;29443 -1;31789 -1;34224 -1;29968 -1;35979 -1;39830 -1;40225 -1;37182 -1;3\
    9623 -1;40021 -1;40707 -1;41526 -1;44486 -1;44604 -1;44692 -1;33738 -1;41341 -1;45242 -1;4\
    5511 -1;36446 -1;42429 -1;45753 -1;46293 -1;42271 -1;46488 -1;46614 -1;46709 -1;43118 -1;4\
    6876 -1;46938 -1;47026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13910 B16128.33;26273 B16128.67;29443 B16128.60;31789 B16128.63;34224 B16128.61;29968 B16\
      128.5;35979 B16128.6;39830 B16128.65;40225 B16128.8;37182 B16128.38;39623 B16128.39;4002\
      1 B16128.40;40707 B16128.41;41526 B16128.13;44486 B16128.14;44604 B16128.66;44692 B16128\
      .16;33738 B16128.54;41341 B16128.55;45242 B16128.56;45511 B16128.57;36446 B16128.21;4242\
      9 B16128.22;45753 B16128.23;46293 B16128.24;42271 B16128.46;46488 B16128.47;46614 B16128\
      .48;46709 B16128.49;43118 B16128.29;46876 B16128.30;46938 B16128.31;47026 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13907 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-81783) 16777216, degreeTerms% "13907 1;13909 -\
    1;30329 -1;31547 -1;31901 -1;34464 -1;37153 -1;39622 -1;40009 -1;40706 -1;37182 -1;39623 -1;40\
    021 -1;40707 -1;41526 -1;44486 -1;44604 -1;44692 -1;39929 -1;45633 -1;45778 -1;45899 -1;42249 \
    -1;46487 -1;46613 -1;46708 -1;42271 -1;46488 -1;46614 -1;46709 -1;43118 -1;46876 -1;46938 -1;4\
    7026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13909 B16128.33;30329 B16128.34;31547 B16128.35;31901 B16128.36;34464 B16128.37;37153 B16\
      128.9;39622 B16128.10;40009 B16128.11;40706 B16128.12;37182 B16128.38;39623 B16128.39;40\
      021 B16128.40;40707 B16128.41;41526 B16128.13;44486 B16128.14;44604 B16128.66;44692 B161\
      28.16;39929 B16128.42;45633 B16128.43;45778 B16128.44;45899 B16128.45;42249 B16128.25;46\
      487 B16128.26;46613 B16128.27;46708 B16128.28;42271 B16128.46;46488 B16128.47;46614 B161\
      28.48;46709 B16128.49;43118 B16128.29;46876 B16128.30;46938 B16128.31;47026 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13907 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2144409) 67108864, degreeTerms% "13907 1;1\
    3908 -1;31015 -1;38420 -1;43937 -1;44988 -1;33703 -1;41295 -1;45201 -1;45508 -1;33738 -1;4\
    1341 -1;45242 -1;45511 -1;36446 -1;42429 -1;45753 -1;46293 -1;39929 -1;45633 -1;45778 -1;4\
    5899 -1;42249 -1;46487 -1;46613 -1;46708 -1;42271 -1;46488 -1;46614 -1;46709 -1;43118 -1;4\
    6876 -1;46938 -1;47026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13908 B16128.33;31015 B16128.50;38420 B16128.51;43937 B16128.52;44988 B16128.53;33703 B16128.1\
    7;41295 B16128.18;45201 B16128.19;45508 B16128.20;33738 B16128.54;41341 B16128.55;45242 B16128\
    .56;45511 B16128.57;36446 B16128.21;42429 B16128.22;45753 B16128.23;46293 B16128.24;39929 B161\
    28.42;45633 B16128.43;45778 B16128.44;45899 B16128.45;42249 B16128.25;46487 B16128.26;46613 B1\
    6128.27;46708 B16128.28;42271 B16128.46;46488 B16128.47;46614 B16128.48;46709 B16128.49;43118 \
    B16128.29;46876 B16128.30;46938 B16128.31;47026 B16128.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16144


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13914 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-13015) 2097152, degreeTerms% "13914 1;1391\
    9 -1;23091 -1;24029 -1;29444 -2;34226 -2;35982 -1;40227 -1;31548 -1;34466 -1;39624 -2;4070\
    8 -2;44487 -1;44693 -1;38417 -1;44987 -1;41343 -2;45514 -2;42450 -1;46297 -1;45631 -1;4590\
    0 -1;46489 -2;46710 -2;46877 -1;47027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13919 B16128.33;23091 B16128.58;24029 B16128.59;29444 B16128.2;34226 B16128.4;29444 B16128.60;\
    34226 B16128.61;35982 B16128.6;40227 B16128.8;31548 B16128.35;34466 B16128.37;39624 B16128.10;\
    40708 B16128.12;39624 B16128.39;40708 B16128.41;44487 B16128.14;44693 B16128.16;38417 B16128.5\
    1;44987 B16128.53;41343 B16128.18;45514 B16128.20;41343 B16128.55;45514 B16128.57;42450 B16128\
    .22;46297 B16128.24;45631 B16128.43;45900 B16128.45;46489 B16128.26;46710 B16128.28;46489 B161\
    28.47;46710 B16128.49;46877 B16128.30;47027 B16128.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13914 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-628039) 33554432, degreeTerms% "13914 1;13918 -\
    1;23342 -1;24029 -1;31799 -2;34226 -2;39840 -1;40227 -1;31908 -1;34466 -1;40042 -2;40708 -2;44\
    615 -1;44693 -1;43927 -1;44987 -1;45244 -2;45514 -2;45768 -1;46297 -1;45777 -1;45900 -1;46615 \
    -2;46710 -2;46939 -1;47027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13918 B16128.33;23342 B16128.62;24029 B16128.59;31799 B16128.3;34226 B16128.4;31799 B16128.63;\
    34226 B16128.61;39840 B16128.7;40227 B16128.8;31908 B16128.68;34466 B16128.37;40042 B16128.11;\
    40708 B16128.12;40042 B16128.40;40708 B16128.41;44615 B16128.15;44693 B16128.16;43927 B16128.5\
    2;44987 B16128.53;45244 B16128.19;45514 B16128.20;45244 B16128.56;45514 B16128.57;45768 B16128\
    .23;46297 B16128.24;45777 B16128.44;45900 B16128.45;46615 B16128.27;46710 B16128.28;46615 B161\
    28.48;46710 B16128.49;46939 B16128.31;47027 B16128.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13914 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-260071) 33554432, degreeTerms% "13914 1;13917 -\
    1;26275 -1;29444 -1;31799 -1;34226 -1;29986 -1;35982 -1;39840 -1;40227 -1;37183 -1;39624 -1;40\
    042 -1;40708 -1;41539 -1;44487 -1;44615 -1;44693 -1;33724 -1;41343 -1;45244 -1;45514 -1;36452 \
    -1;42450 -1;45768 -1;46297 -1;42261 -1;46489 -1;46615 -1;46710 -1;43125 -1;46877 -1;46939 -1;4\
    7027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13917 B16128.0;26275 B16128.1;29444 B16128.2;31799 B16128.3;34226 B16128.4;29986 B16128.5;3598\
    2 B16128.6;39840 B16128.7;40227 B16128.8;37183 B16128.9;39624 B16128.10;40042 B16128.11;40708 \
    B16128.12;41539 B16128.13;44487 B16128.14;44615 B16128.15;44693 B16128.16;33724 B16128.17;4134\
    3 B16128.18;45244 B16128.19;45514 B16128.20;36452 B16128.21;42450 B16128.22;45768 B16128.23;46\
    297 B16128.24;42261 B16128.25;46489 B16128.26;46615 B16128.27;46710 B16128.28;43125 B16128.29;\
    46877 B16128.30;46939 B16128.31;47027 B16128.32"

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

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-260071) 33554432, degreeTerms% "13914 1;13917 -\
    1;26275 -1;29444 -1;31799 -1;34226 -1;29986 -1;35982 -1;39840 -1;40227 -1;37183 -1;39624 -1;40\
    042 -1;40708 -1;41539 -1;44487 -1;44615 -1;44693 -1;33724 -1;41343 -1;45244 -1;45514 -1;36452 \
    -1;42450 -1;45768 -1;46297 -1;42261 -1;46489 -1;46615 -1;46710 -1;43125 -1;46877 -1;46939 -1;4\
    7027 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13914 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-756649) 67108864, degreeTerms% "13914 1;13916 -\
    1;30330 -1;31548 -1;31908 -1;34466 -1;37183 -2;39624 -2;40042 -2;40708 -2;41539 -1;44487 -1;44\
    615 -1;44693 -1;39904 -1;45631 -1;45777 -1;45900 -1;42261 -2;46489 -2;46615 -2;46710 -2;43125 \
    -1;46877 -1;46939 -1;47027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13916 B16128.33;30330 B16128.34;31548 B16128.35;31908 B16128.68;34466 B16128.37;37183 B16\
      128.9;39624 B16128.10;40042 B16128.11;40708 B16128.12;37183 B16128.38;39624 B16128.39;40\
      042 B16128.40;40708 B16128.41;41539 B16128.13;44487 B16128.14;44615 B16128.15;44693 B161\
      28.16;39904 B16128.42;45631 B16128.43;45777 B16128.44;45900 B16128.45;42261 B16128.25;46\
      489 B16128.26;46615 B16128.27;46710 B16128.28;42261 B16128.46;46489 B16128.47;46615 B161\
      28.48;46710 B16128.49;43125 B16128.29;46877 B16128.30;46939 B16128.31;47027 B16128.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13914 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-825345) 67108864, degreeTerms% "13914 1;13915 -\
    1;30989 -1;38417 -1;43927 -1;44987 -1;33724 -2;41343 -2;45244 -2;45514 -2;36452 -1;42450 -1;45\
    768 -1;46297 -1;39904 -1;45631 -1;45777 -1;45900 -1;42261 -2;46489 -2;46615 -2;46710 -2;43125 \
    -1;46877 -1;46939 -1;47027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13915 B16128.33;30989 B16128.50;38417 B16128.51;43927 B16128.52;44987 B16128.53;33724 B16128.1\
    7;41343 B16128.18;45244 B16128.19;45514 B16128.20;33724 B16128.54;41343 B16128.55;45244 B16128\
    .56;45514 B16128.57;36452 B16128.21;42450 B16128.22;45768 B16128.23;46297 B16128.24;39904 B161\
    28.42;45631 B16128.43;45777 B16128.44;45900 B16128.45;42261 B16128.25;46489 B16128.26;46615 B1\
    6128.27;46710 B16128.28;42261 B16128.46;46489 B16128.47;46615 B16128.48;46710 B16128.49;43125 \
    B16128.29;46877 B16128.30;46939 B16128.31;47027 B16128.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13920 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (47989) 16777216, degreeTerms% "13920 1;1392\
    5 -1;23092 -1;24030 -1;29440 -2;34227 -2;35978 -1;40228 -1;31549 -1;34469 -1;39626 -2;4071\
    0 -2;44488 -1;44694 -1;38419 -1;44990 -1;41284 -2;45507 -2;42396 -1;46291 -1;45634 -1;4590\
    4 -1;46463 -2;46711 -2;46863 -1;47028 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13925 B16128.33;23092 B16128.58;24030 B16128.59;29440 B16128.2;34227 B16128.4;29440 B16128.60;\
    34227 B16128.61;35978 B16128.6;40228 B16128.8;31549 B16128.35;34469 B16128.37;39626 B16128.10;\
    40710 B16128.12;39626 B16128.39;40710 B16128.41;44488 B16128.14;44694 B16128.16;38419 B16128.5\
    1;44990 B16128.53;41284 B16128.18;45507 B16128.20;41284 B16128.55;45507 B16128.57;42396 B16128\
    .22;46291 B16128.24;45634 B16128.43;45904 B16128.45;46463 B16128.69;46711 B16128.28;46463 B161\
    28.70;46711 B16128.49;46863 B16128.71;47028 B16128.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13920 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-556325) 67108864, degreeTerms% "13920 1;13924 -\
    1;23361 -1;24030 -1;31823 -2;34227 -2;39841 -1;40228 -1;31917 -1;34469 -1;40063 -2;40710 -2;44\
    616 -1;44694 -1;43966 -1;44990 -1;45190 -2;45507 -2;45733 -1;46291 -1;45780 -1;45904 -1;46620 \
    -2;46711 -2;46940 -1;47028 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13924 B16128.33;23361 B16128.62;24030 B16128.59;31823 B16128.3;34227 B16128.4;31823 B16128.63;\
    34227 B16128.61;39841 B16128.7;40228 B16128.8;31917 B16128.36;34469 B16128.37;40063 B16128.11;\
    40710 B16128.12;40063 B16128.40;40710 B16128.41;44616 B16128.15;44694 B16128.16;43966 B16128.5\
    2;44990 B16128.53;45190 B16128.19;45507 B16128.20;45190 B16128.56;45507 B16128.57;45733 B16128\
    .23;46291 B16128.24;45780 B16128.44;45904 B16128.45;46620 B16128.27;46711 B16128.28;46620 B161\
    28.48;46711 B16128.49;46940 B16128.31;47028 B16128.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13920 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-102079) 67108864, degreeTerms% "13920 1;13923 -\
    1;26233 -1;29440 -1;31823 -1;34227 -1;29948 -1;35978 -1;39841 -1;40228 -1;37162 -1;39626 -1;40\
    063 -1;40710 -1;41496 -1;44488 -1;44616 -1;44694 -1;33673 -1;41284 -1;45190 -1;45507 -1;36422 \
    -1;42396 -1;45733 -1;46291 -1;42234 -1;46463 -1;46620 -1;46711 -1;43093 -1;46863 -1;46940 -1;4\
    7028 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13923 B16128.0;26233 B16128.1;29440 B16128.2;31823 B16128.3;34227 B16128.4;29948 B16128.5;3597\
    8 B16128.6;39841 B16128.7;40228 B16128.8;37162 B16128.9;39626 B16128.10;40063 B16128.11;40710 \
    B16128.12;41496 B16128.13;44488 B16128.14;44616 B16128.15;44694 B16128.16;33673 B16128.17;4128\
    4 B16128.18;45190 B16128.19;45507 B16128.20;36422 B16128.21;42396 B16128.22;45733 B16128.23;46\
    291 B16128.24;42234 B16128.72;46463 B16128.69;46620 B16128.27;46711 B16128.28;43093 B16128.29;\
    46863 B16128.71;46940 B16128.31;47028 B16128.32"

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

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-102079) 67108864, degreeTerms% "13920 1;13923 -\
    1;26233 -1;29440 -1;31823 -1;34227 -1;29948 -1;35978 -1;39841 -1;40228 -1;37162 -1;39626 -1;40\
    063 -1;40710 -1;41496 -1;44488 -1;44616 -1;44694 -1;33673 -1;41284 -1;45190 -1;45507 -1;36422 \
    -1;42396 -1;45733 -1;46291 -1;42234 -1;46463 -1;46620 -1;46711 -1;43093 -1;46863 -1;46940 -1;4\
    7028 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13920 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-37929) 4194304, degreeTerms% "13920 1;1392\
    2 -1;30331 -1;31549 -1;31917 -1;34469 -1;37162 -2;39626 -2;40063 -2;40710 -2;41496 -1;4448\
    8 -1;44616 -1;44694 -1;39927 -1;45634 -1;45780 -1;45904 -1;42234 -2;46463 -2;46620 -2;4671\
    1 -2;43093 -1;46863 -1;46940 -1;47028 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13922 B16128.33;30331 B16128.34;31549 B16128.35;31917 B16128.36;34469 B16128.37;37162 B16\
      128.9;39626 B16128.10;40063 B16128.11;40710 B16128.12;37162 B16128.38;39626 B16128.39;40\
      063 B16128.40;40710 B16128.41;41496 B16128.13;44488 B16128.14;44616 B16128.15;44694 B161\
      28.16;39927 B16128.42;45634 B16128.43;45780 B16128.44;45904 B16128.45;42234 B16128.72;46\
      463 B16128.69;46620 B16128.27;46711 B16128.28;42234 B16128.73;46463 B16128.70;46620 B161\
      28.48;46711 B16128.49;43093 B16128.29;46863 B16128.71;46940 B16128.31;47028 B16128.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13920 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (196821) 67108864, degreeTerms% "13920 1;13921 -\
    1;31000 -1;38419 -1;43966 -1;44990 -1;33673 -2;41284 -2;45190 -2;45507 -2;36422 -1;42396 -1;45\
    733 -1;46291 -1;39927 -1;45634 -1;45780 -1;45904 -1;42234 -2;46463 -2;46620 -2;46711 -2;43093 \
    -1;46863 -1;46940 -1;47028 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13921 B16128.33;31000 B16128.50;38419 B16128.51;43966 B16128.52;44990 B16128.53;33673 B16128.1\
    7;41284 B16128.18;45190 B16128.19;45507 B16128.20;33673 B16128.54;41284 B16128.55;45190 B16128\
    .56;45507 B16128.57;36422 B16128.21;42396 B16128.22;45733 B16128.23;46291 B16128.24;39927 B161\
    28.42;45634 B16128.43;45780 B16128.44;45904 B16128.45;42234 B16128.72;46463 B16128.69;46620 B1\
    6128.27;46711 B16128.28;42234 B16128.73;46463 B16128.70;46620 B16128.48;46711 B16128.49;43093 \
    B16128.29;46863 B16128.71;46940 B16128.31;47028 B16128.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13926 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-238347) 16777216, degreeTerms% "13926 1;13\
    932 -1;23093 -1;24031 -1;29441 -1;34228 -1;29445 -1;34230 -1;35980 -1;40230 -1;31545 -1;34\
    467 -1;39625 -1;40709 -1;39628 -1;40711 -1;44489 -1;44695 -1;38421 -1;44991 -1;41314 -1;45\
    510 -1;41342 -1;45512 -1;42436 -1;46294 -1;45629 -1;45903 -1;46490 -1;46712 -1;46491 -1;46\
    713 -1;46878 -1;47029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13932 B16128.33;23093 B16128.58;24031 B16128.59;29441 B16128.2;34228 B16128.4;29445 B16128.60;\
    34230 B16128.61;35980 B16128.6;40230 B16128.8;31545 B16128.35;34467 B16128.37;39625 B16128.10;\
    40709 B16128.12;39628 B16128.39;40711 B16128.41;44489 B16128.14;44695 B16128.16;38421 B16128.5\
    1;44991 B16128.53;41314 B16128.18;45510 B16128.20;41342 B16128.55;45512 B16128.57;42436 B16128\
    .22;46294 B16128.24;45629 B16128.43;45903 B16128.45;46490 B16128.69;46712 B16128.28;46491 B161\
    28.47;46713 B16128.49;46878 B16128.71;47029 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13926 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-932781) 67108864, degreeTerms% "13926 1;13\
    931 -1;23362 -1;24031 -1;31829 -1;34228 -1;31843 -1;34230 -1;39843 -1;40230 -1;31915 -1;34\
    467 -1;40062 -1;40709 -1;40065 -1;40711 -1;44618 -1;44695 -1;43967 -1;44991 -1;45220 -1;45\
    510 -1;45243 -1;45512 -1;45760 -1;46294 -1;45775 -1;45903 -1;46619 -1;46712 -1;46621 -1;46\
    713 -1;46941 -1;47029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13931 B16128.33;23362 B16128.62;24031 B16128.59;31829 B16128.3;34228 B16128.4;31843 B16128.63;\
    34230 B16128.61;39843 B16128.7;40230 B16128.8;31915 B16128.68;34467 B16128.37;40062 B16128.11;\
    40709 B16128.12;40065 B16128.40;40711 B16128.41;44618 B16128.15;44695 B16128.16;43967 B16128.5\
    2;44991 B16128.53;45220 B16128.19;45510 B16128.20;45243 B16128.56;45512 B16128.57;45760 B16128\
    .23;46294 B16128.24;45775 B16128.44;45903 B16128.45;46619 B16128.27;46712 B16128.28;46621 B161\
    28.48;46713 B16128.49;46941 B16128.31;47029 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13926 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-182021) 16777216, degreeTerms% "13926 1;13\
    930 -1;26250 -1;29441 -1;31829 -1;34228 -1;29975 -1;35980 -1;39843 -1;40230 -1;37132 -1;39\
    625 -1;40062 -1;40709 -1;41508 -1;44489 -1;44618 -1;44695 -1;33694 -1;41314 -1;45220 -1;45\
    510 -1;36438 -1;42436 -1;45760 -1;46294 -1;42232 -1;46490 -1;46619 -1;46712 -1;43102 -1;46\
    878 -1;46941 -1;47029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13930 B16128.33;26250 B16128.1;29441 B16128.2;31829 B16128.3;34228 B16128.4;29975 B16128.5;359\
    80 B16128.6;39843 B16128.7;40230 B16128.8;37132 B16128.9;39625 B16128.10;40062 B16128.11;4070\
    9 B16128.12;41508 B16128.13;44489 B16128.14;44618 B16128.15;44695 B16128.16;33694 B16128.17;41\
    314 B16128.18;45220 B16128.19;45510 B16128.20;36438 B16128.21;42436 B16128.22;45760 B16128.23;\
    46294 B16128.24;42232 B16128.25;46490 B16128.69;46619 B16128.27;46712 B16128.28;43102 B16128.2\
    9;46878 B16128.71;46941 B16128.31;47029 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13926 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-253973) 16777216, degreeTerms% "13926 1;13\
    929 -1;26274 -1;29445 -1;31843 -1;34230 -1;29975 -1;35980 -1;39843 -1;40230 -1;37178 -1;39\
    628 -1;40065 -1;40711 -1;41508 -1;44489 -1;44618 -1;44695 -1;33736 -1;41342 -1;45243 -1;45\
    512 -1;36438 -1;42436 -1;45760 -1;46294 -1;42266 -1;46491 -1;46621 -1;46713 -1;43102 -1;46\
    878 -1;46941 -1;47029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13929 B16128.33;26274 B16128.67;29445 B16128.60;31843 B16128.63;34230 B16128.61;29975 B16\
      128.5;35980 B16128.6;39843 B16128.7;40230 B16128.8;37178 B16128.38;39628 B16128.39;4006\
      5 B16128.40;40711 B16128.41;41508 B16128.13;44489 B16128.14;44618 B16128.15;44695 B16128\
      .16;33736 B16128.54;41342 B16128.55;45243 B16128.56;45512 B16128.57;36438 B16128.21;4243\
      6 B16128.22;45760 B16128.23;46294 B16128.24;42266 B16128.46;46491 B16128.47;46621 B16128\
      .48;46713 B16128.49;43102 B16128.29;46878 B16128.71;46941 B16128.31;47029 B16128.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16160


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13926 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-328075) 67108864, degreeTerms% "13926 1;13928 -\
    1;30325 -1;31545 -1;31915 -1;34467 -1;37132 -1;39625 -1;40062 -1;40709 -1;37178 -1;39628 -1;40\
    065 -1;40711 -1;41508 -1;44489 -1;44618 -1;44695 -1;39918 -1;45629 -1;45775 -1;45903 -1;42232 \
    -1;46490 -1;46619 -1;46712 -1;42266 -1;46491 -1;46621 -1;46713 -1;43102 -1;46878 -1;46941 -1;4\
    7029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13928 B16128.33;30325 B16128.34;31545 B16128.35;31915 B16128.68;34467 B16128.37;37132 B16\
      128.9;39625 B16128.10;40062 B16128.11;40709 B16128.12;37178 B16128.38;39628 B16128.39;40\
      065 B16128.40;40711 B16128.41;41508 B16128.13;44489 B16128.14;44618 B16128.15;44695 B161\
      28.16;39918 B16128.42;45629 B16128.43;45775 B16128.44;45903 B16128.45;42232 B16128.25;46\
      490 B16128.69;46619 B16128.27;46712 B16128.28;42266 B16128.46;46491 B16128.47;46621 B161\
      28.48;46713 B16128.49;43102 B16128.29;46878 B16128.71;46941 B16128.31;47029 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13926 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1181345) 67108864, degreeTerms% "13926 1;13\
    927 -1;31012 -1;38421 -1;43967 -1;44991 -1;33694 -1;41314 -1;45220 -1;45510 -1;33736 -1;41\
    342 -1;45243 -1;45512 -1;36438 -1;42436 -1;45760 -1;46294 -1;39918 -1;45629 -1;45775 -1;45\
    903 -1;42232 -1;46490 -1;46619 -1;46712 -1;42266 -1;46491 -1;46621 -1;46713 -1;43102 -1;46\
    878 -1;46941 -1;47029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13927 B16128.33;31012 B16128.50;38421 B16128.51;43967 B16128.52;44991 B16128.53;33694 B16128.1\
    7;41314 B16128.18;45220 B16128.19;45510 B16128.20;33736 B16128.54;41342 B16128.55;45243 B16128\
    .56;45512 B16128.57;36438 B16128.21;42436 B16128.22;45760 B16128.23;46294 B16128.24;39918 B161\
    28.42;45629 B16128.43;45775 B16128.44;45903 B16128.45;42232 B16128.25;46490 B16128.69;46619 B1\
    6128.27;46712 B16128.28;42266 B16128.46;46491 B16128.47;46621 B16128.48;46713 B16128.49;43102 \
    B16128.29;46878 B16128.71;46941 B16128.31;47029 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13933 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1727717) 67108864, degreeTerms% "13933 1;13938 \
    -1;23094 -1;24032 -1;29446 -2;34241 -2;35970 -1;40231 -1;31561 -1;34490 -1;39651 -2;40724 -2;4\
    4492 -1;44696 -1;38395 -1;44966 -1;41327 -2;45495 -2;42439 -1;46281 -1;45635 -1;45917 -1;4649\
    2 -2;46714 -2;46879 -1;47030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13938 B16128.33;23094 B16128.58;24032 B16128.59;29446 B16128.2;34241 B16128.4;29446 B16128.60;\
    34241 B16128.61;35970 B16128.6;40231 B16128.8;31561 B16128.35;34490 B16128.37;39651 B16128.10;\
    40724 B16128.12;39651 B16128.39;40724 B16128.41;44492 B16128.14;44696 B16128.16;38395 B16128.5\
    1;44966 B16128.53;41327 B16128.18;45495 B16128.20;41327 B16128.55;45495 B16128.57;42439 B16128\
    .22;46281 B16128.24;45635 B16128.43;45917 B16128.45;46492 B16128.26;46714 B16128.28;46492 B161\
    28.47;46714 B16128.49;46879 B16128.30;47030 B16128.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13933 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2098387) 67108864, degreeTerms% "13933 1;13937 \
    -1;23363 -1;24032 -1;31844 -2;34241 -2;39844 -1;40231 -1;31925 -1;34490 -1;40074 -2;40724 -2;4\
    4620 -1;44696 -1;43948 -1;44966 -1;45234 -2;45495 -2;45763 -1;46281 -1;45793 -1;45917 -1;4662\
    2 -2;46714 -2;46942 -1;47030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13937 B16128.33;23363 B16128.62;24032 B16128.59;31844 B16128.3;34241 B16128.4;31844 B16128.63;\
    34241 B16128.61;39844 B16128.7;40231 B16128.8;31925 B16128.36;34490 B16128.37;40074 B16128.11;\
    40724 B16128.12;40074 B16128.40;40724 B16128.41;44620 B16128.15;44696 B16128.16;43948 B16128.5\
    2;44966 B16128.53;45234 B16128.19;45495 B16128.20;45234 B16128.56;45495 B16128.57;45763 B16128\
    .23;46281 B16128.24;45793 B16128.64;45917 B16128.45;46622 B16128.27;46714 B16128.28;46622 B161\
    28.48;46714 B16128.49;46942 B16128.31;47030 B16128.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13933 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-986345) 33554432, degreeTerms% "13933 1;13936 -\
    1;26267 -1;29446 -1;31844 -1;34241 -1;29982 -1;35970 -1;39844 -1;40231 -1;37199 -1;39651 -1;40\
    074 -1;40724 -1;41543 -1;44492 -1;44620 -1;44696 -1;33712 -1;41327 -1;45234 -1;45495 -1;36447 \
    -1;42439 -1;45763 -1;46281 -1;42253 -1;46492 -1;46622 -1;46714 -1;43119 -1;46879 -1;46942 -1;4\
    7030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13936 B16128.0;26267 B16128.1;29446 B16128.2;31844 B16128.3;34241 B16128.4;29982 B16128.5;3597\
    0 B16128.6;39844 B16128.7;40231 B16128.8;37199 B16128.9;39651 B16128.10;40074 B16128.11;40724 \
    B16128.12;41543 B16128.13;44492 B16128.14;44620 B16128.15;44696 B16128.16;33712 B16128.17;4132\
    7 B16128.18;45234 B16128.19;45495 B16128.20;36447 B16128.21;42439 B16128.22;45763 B16128.23;46\
    281 B16128.24;42253 B16128.72;46492 B16128.26;46622 B16128.27;46714 B16128.28;43119 B16128.29;\
    46879 B16128.30;46942 B16128.31;47030 B16128.32"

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

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-986345) 33554432, degreeTerms% "13933 1;13936 -\
    1;26267 -1;29446 -1;31844 -1;34241 -1;29982 -1;35970 -1;39844 -1;40231 -1;37199 -1;39651 -1;40\
    074 -1;40724 -1;41543 -1;44492 -1;44620 -1;44696 -1;33712 -1;41327 -1;45234 -1;45495 -1;36447 \
    -1;42439 -1;45763 -1;46281 -1;42253 -1;46492 -1;46622 -1;46714 -1;43119 -1;46879 -1;46942 -1;4\
    7030 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13933 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-834507) 33554432, degreeTerms% "13933 1;13935 -\
    1;30355 -1;31561 -1;31925 -1;34490 -1;37199 -2;39651 -2;40074 -2;40724 -2;41543 -1;44492 -1;44\
    620 -1;44696 -1;39892 -1;45635 -1;45793 -1;45917 -1;42253 -2;46492 -2;46622 -2;46714 -2;43119 \
    -1;46879 -1;46942 -1;47030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13935 B16128.33;30355 B16128.34;31561 B16128.35;31925 B16128.36;34490 B16128.37;37199 B16\
      128.9;39651 B16128.10;40074 B16128.11;40724 B16128.12;37199 B16128.38;39651 B16128.39;40\
      074 B16128.40;40724 B16128.41;41543 B16128.13;44492 B16128.14;44620 B16128.15;44696 B161\
      28.16;39892 B16128.42;45635 B16128.43;45793 B16128.64;45917 B16128.45;42253 B16128.72;46\
      492 B16128.26;46622 B16128.27;46714 B16128.28;42253 B16128.73;46492 B16128.47;46622 B161\
      28.48;46714 B16128.49;43119 B16128.29;46879 B16128.30;46942 B16128.31;47030 B16128.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13933 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-177033) 16777216, degreeTerms% "13933 1;13934 -\
    1;30975 -1;38395 -1;43948 -1;44966 -1;33712 -2;41327 -2;45234 -2;45495 -2;36447 -1;42439 -1;45\
    763 -1;46281 -1;39892 -1;45635 -1;45793 -1;45917 -1;42253 -2;46492 -2;46622 -2;46714 -2;43119 \
    -1;46879 -1;46942 -1;47030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13934 B16128.33;30975 B16128.50;38395 B16128.51;43948 B16128.52;44966 B16128.53;33712 B16128.1\
    7;41327 B16128.18;45234 B16128.19;45495 B16128.20;33712 B16128.54;41327 B16128.55;45234 B16128\
    .56;45495 B16128.57;36447 B16128.21;42439 B16128.22;45763 B16128.23;46281 B16128.24;39892 B161\
    28.42;45635 B16128.43;45793 B16128.64;45917 B16128.45;42253 B16128.72;46492 B16128.26;46622 B1\
    6128.27;46714 B16128.28;42253 B16128.73;46492 B16128.47;46622 B16128.48;46714 B16128.49;43119 \
    B16128.29;46879 B16128.30;46942 B16128.31;47030 B16128.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13939 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-676537) 33554432, degreeTerms% "13939 1;13945 -\
    1;23096 -1;24034 -1;29448 -1;34242 -1;29452 -1;34243 -1;35973 -1;40232 -1;31565 -1;34491 -1;39\
    652 -1;40725 -1;39653 -1;40726 -1;44493 -1;44697 -1;38402 -1;44971 -1;41293 -1;45498 -1;41330 \
    -1;45501 -1;42427 -1;46285 -1;45642 -1;45919 -1;46495 -1;46719 -1;46496 -1;46720 -1;46881 -1;4\
    7031 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13945 B16128.33;23096 B16128.58;24034 B16128.59;29448 B16128.2;34242 B16128.4;29452 B16128.60;\
    34243 B16128.61;35973 B16128.6;40232 B16128.8;31565 B16128.35;34491 B16128.37;39652 B16128.10;\
    40725 B16128.12;39653 B16128.39;40726 B16128.41;44493 B16128.14;44697 B16128.16;38402 B16128.5\
    1;44971 B16128.53;41293 B16128.18;45498 B16128.20;41330 B16128.55;45501 B16128.57;42427 B16128\
    .22;46285 B16128.24;45642 B16128.43;45919 B16128.45;46495 B16128.69;46719 B16128.28;46496 B161\
    28.47;46720 B16128.49;46881 B16128.71;47031 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13939 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-985715) 67108864, degreeTerms% "13939 1;13944 -\
    1;23335 -1;24034 -1;31779 -1;34242 -1;31790 -1;34243 -1;39831 -1;40232 -1;31904 -1;34491 -1;40\
    011 -1;40725 -1;40023 -1;40726 -1;44605 -1;44697 -1;43933 -1;44971 -1;45200 -1;45498 -1;45236 \
    -1;45501 -1;45752 -1;46285 -1;45795 -1;45919 -1;46624 -1;46719 -1;46625 -1;46720 -1;46943 -1;4\
    7031 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13944 B16128.33;23335 B16128.62;24034 B16128.59;31779 B16128.3;34242 B16128.4;31790 B1612\
      8.63;34243 B16128.61;39831 B16128.65;40232 B16128.8;31904 B16128.36;34491 B16128.37;4001\
      1 B16128.11;40725 B16128.12;40023 B16128.40;40726 B16128.41;44605 B16128.66;44697 B16128\
      .16;43933 B16128.52;44971 B16128.53;45200 B16128.19;45498 B16128.20;45236 B16128.56;4550\
      1 B16128.57;45752 B16128.23;46285 B16128.24;45795 B16128.64;45919 B16128.45;46624 B16128\
      .27;46719 B16128.28;46625 B16128.48;46720 B16128.49;46943 B16128.31;47031 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13939 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-313791) 33554432, degreeTerms% "13939 1;13\
    943 -1;26241 -1;29448 -1;31779 -1;34242 -1;29967 -1;35973 -1;39831 -1;40232 -1;37157 -1;39\
    652 -1;40011 -1;40725 -1;41528 -1;44493 -1;44605 -1;44697 -1;33697 -1;41293 -1;45200 -1;45\
    498 -1;36443 -1;42427 -1;45752 -1;46285 -1;42245 -1;46495 -1;46624 -1;46719 -1;43116 -1;46\
    881 -1;46943 -1;47031 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13943 B16128.33;26241 B16128.1;29448 B16128.2;31779 B16128.3;34242 B16128.4;29967 B16128.5;359\
    73 B16128.6;39831 B16128.65;40232 B16128.8;37157 B16128.9;39652 B16128.10;40011 B16128.11;4072\
    5 B16128.12;41528 B16128.13;44493 B16128.14;44605 B16128.66;44697 B16128.16;33697 B16128.17;41\
    293 B16128.18;45200 B16128.19;45498 B16128.20;36443 B16128.21;42427 B16128.22;45752 B16128.23;\
    46285 B16128.24;42245 B16128.25;46495 B16128.69;46624 B16128.27;46719 B16128.28;43116 B16128.2\
    9;46881 B16128.71;46943 B16128.31;47031 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13939 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-700617) 67108864, degreeTerms% "13939 1;13\
    942 -1;26269 -1;29452 -1;31790 -1;34243 -1;29967 -1;35973 -1;39831 -1;40232 -1;37200 -1;39\
    653 -1;40023 -1;40726 -1;41528 -1;44493 -1;44605 -1;44697 -1;33717 -1;41330 -1;45236 -1;45\
    501 -1;36443 -1;42427 -1;45752 -1;46285 -1;42257 -1;46496 -1;46625 -1;46720 -1;43116 -1;46\
    881 -1;46943 -1;47031 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13942 B16128.33;26269 B16128.67;29452 B16128.60;31790 B16128.63;34243 B16128.61;29967 B16\
      128.5;35973 B16128.6;39831 B16128.65;40232 B16128.8;37200 B16128.38;39653 B16128.39;4002\
      3 B16128.40;40726 B16128.41;41528 B16128.13;44493 B16128.14;44605 B16128.66;44697 B16128\
      .16;33717 B16128.54;41330 B16128.55;45236 B16128.56;45501 B16128.57;36443 B16128.21;4242\
      7 B16128.22;45752 B16128.23;46285 B16128.24;42257 B16128.73;46496 B16128.47;46625 B16128\
      .48;46720 B16128.49;43116 B16128.29;46881 B16128.71;46943 B16128.31;47031 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13939 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-289439) 33554432, degreeTerms% "13939 1;13\
    941 -1;30356 -1;31565 -1;31904 -1;34491 -1;37157 -1;39652 -1;40011 -1;40725 -1;37200 -1;39\
    653 -1;40023 -1;40726 -1;41528 -1;44493 -1;44605 -1;44697 -1;39900 -1;45642 -1;45795 -1;45\
    919 -1;42245 -1;46495 -1;46624 -1;46719 -1;42257 -1;46496 -1;46625 -1;46720 -1;43116 -1;46\
    881 -1;46943 -1;47031 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13941 B16128.33;30356 B16128.34;31565 B16128.35;31904 B16128.36;34491 B16128.37;37157 B16\
      128.9;39652 B16128.10;40011 B16128.11;40725 B16128.12;37200 B16128.38;39653 B16128.39;40\
      023 B16128.40;40726 B16128.41;41528 B16128.13;44493 B16128.14;44605 B16128.66;44697 B161\
      28.16;39900 B16128.42;45642 B16128.43;45795 B16128.64;45919 B16128.45;42245 B16128.25;46\
      495 B16128.69;46624 B16128.27;46719 B16128.28;42257 B16128.73;46496 B16128.47;46625 B161\
      28.48;46720 B16128.49;43116 B16128.29;46881 B16128.71;46943 B16128.31;47031 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13939 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-644469) 67108864, degreeTerms% "13939 1;13\
    940 -1;30981 -1;38402 -1;43933 -1;44971 -1;33697 -1;41293 -1;45200 -1;45498 -1;33717 -1;41\
    330 -1;45236 -1;45501 -1;36443 -1;42427 -1;45752 -1;46285 -1;39900 -1;45642 -1;45795 -1;45\
    919 -1;42245 -1;46495 -1;46624 -1;46719 -1;42257 -1;46496 -1;46625 -1;46720 -1;43116 -1;46\
    881 -1;46943 -1;47031 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13940 B16128.33;30981 B16128.50;38402 B16128.51;43933 B16128.52;44971 B16128.53;33697 B16128.1\
    7;41293 B16128.18;45200 B16128.19;45498 B16128.20;33717 B16128.54;41330 B16128.55;45236 B16128\
    .56;45501 B16128.57;36443 B16128.21;42427 B16128.22;45752 B16128.23;46285 B16128.24;39900 B161\
    28.42;45642 B16128.43;45795 B16128.64;45919 B16128.45;42245 B16128.25;46495 B16128.69;46624 B1\
    6128.27;46719 B16128.28;42257 B16128.73;46496 B16128.47;46625 B16128.48;46720 B16128.49;43116 \
    B16128.29;46881 B16128.71;46943 B16128.31;47031 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13946 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2207229) 67108864, degreeTerms% "13946 1;1\
    3951 -1;23097 -1;24035 -1;29453 -2;34245 -2;35975 -1;40234 -1;31566 -1;34493 -1;39654 -2;4\
    0727 -2;44494 -1;44698 -1;38399 -1;44970 -1;41332 -2;45504 -2;42443 -1;46289 -1;45640 -1;4\
    5920 -1;46497 -2;46721 -2;46882 -1;47032 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13951 B16128.33;23097 B16128.58;24035 B16128.59;29453 B16128.2;34245 B16128.4;29453 B16128.60;\
    34245 B16128.61;35975 B16128.6;40234 B16128.8;31566 B16128.35;34493 B16128.37;39654 B16128.10;\
    40727 B16128.12;39654 B16128.39;40727 B16128.41;44494 B16128.14;44698 B16128.16;38399 B16128.5\
    1;44970 B16128.53;41332 B16128.18;45504 B16128.20;41332 B16128.55;45504 B16128.57;42443 B16128\
    .22;46289 B16128.24;45640 B16128.43;45920 B16128.45;46497 B16128.26;46721 B16128.28;46497 B161\
    28.47;46721 B16128.49;46882 B16128.30;47032 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13946 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-249399) 33554432, degreeTerms% "13946 1;13950 \
    -1;23343 -1;24035 -1;31800 -2;34245 -2;39845 -1;40234 -1;31912 -1;34493 -1;40044 -2;40727 -2;4\
    4621 -1;44698 -1;43924 -1;44970 -1;45238 -2;45504 -2;45765 -1;46289 -1;45796 -1;45920 -1;4662\
    6 -2;46721 -2;46944 -1;47032 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13950 B16128.33;23343 B16128.62;24035 B16128.59;31800 B16128.3;34245 B16128.4;31800 B16128.63;\
    34245 B16128.61;39845 B16128.7;40234 B16128.8;31912 B16128.68;34493 B16128.37;40044 B16128.11;\
    40727 B16128.12;40044 B16128.40;40727 B16128.41;44621 B16128.15;44698 B16128.16;43924 B16128.5\
    2;44970 B16128.53;45238 B16128.19;45504 B16128.20;45238 B16128.56;45504 B16128.57;45765 B16128\
    .23;46289 B16128.24;45796 B16128.64;45920 B16128.45;46626 B16128.27;46721 B16128.28;46626 B161\
    28.48;46721 B16128.49;46944 B16128.31;47032 B16128.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16176


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13946 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (69823) 67108864, degreeTerms% "13946 1;1394\
    9 -1;26271 -1;29453 -1;31800 -1;34245 -1;29984 -1;35975 -1;39845 -1;40234 -1;37201 -1;3965\
    4 -1;40044 -1;40727 -1;41544 -1;44494 -1;44621 -1;44698 -1;33713 -1;41332 -1;45238 -1;4550\
    4 -1;36448 -1;42443 -1;45765 -1;46289 -1;42254 -1;46497 -1;46626 -1;46721 -1;43121 -1;4688\
    2 -1;46944 -1;47032 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13949 B16128.0;26271 B16128.1;29453 B16128.2;31800 B16128.3;34245 B16128.4;29984 B16128.5;3597\
    5 B16128.6;39845 B16128.7;40234 B16128.8;37201 B16128.9;39654 B16128.10;40044 B16128.11;40727 \
    B16128.12;41544 B16128.13;44494 B16128.14;44621 B16128.15;44698 B16128.16;33713 B16128.17;4133\
    2 B16128.18;45238 B16128.19;45504 B16128.20;36448 B16128.21;42443 B16128.22;45765 B16128.23;46\
    289 B16128.24;42254 B16128.25;46497 B16128.26;46626 B16128.27;46721 B16128.28;43121 B16128.29;\
    46882 B16128.30;46944 B16128.31;47032 B16128.32"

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

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (69823) 67108864, degreeTerms% "13946 1;1394\
    9 -1;26271 -1;29453 -1;31800 -1;34245 -1;29984 -1;35975 -1;39845 -1;40234 -1;37201 -1;3965\
    4 -1;40044 -1;40727 -1;41544 -1;44494 -1;44621 -1;44698 -1;33713 -1;41332 -1;45238 -1;4550\
    4 -1;36448 -1;42443 -1;45765 -1;46289 -1;42254 -1;46497 -1;46626 -1;46721 -1;43121 -1;4688\
    2 -1;46944 -1;47032 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13946 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-740289) 33554432, degreeTerms% "13946 1;13948 -\
    1;30357 -1;31566 -1;31912 -1;34493 -1;37201 -2;39654 -2;40044 -2;40727 -2;41544 -1;44494 -1;44\
    621 -1;44698 -1;39893 -1;45640 -1;45796 -1;45920 -1;42254 -2;46497 -2;46626 -2;46721 -2;43121 \
    -1;46882 -1;46944 -1;47032 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13948 B16128.33;30357 B16128.34;31566 B16128.35;31912 B16128.68;34493 B16128.37;37201 B16\
      128.9;39654 B16128.10;40044 B16128.11;40727 B16128.12;37201 B16128.38;39654 B16128.39;40\
      044 B16128.40;40727 B16128.41;41544 B16128.13;44494 B16128.14;44621 B16128.15;44698 B161\
      28.16;39893 B16128.42;45640 B16128.43;45796 B16128.64;45920 B16128.45;42254 B16128.25;46\
      497 B16128.26;46626 B16128.27;46721 B16128.28;42254 B16128.46;46497 B16128.47;46626 B161\
      28.48;46721 B16128.49;43121 B16128.29;46882 B16128.30;46944 B16128.31;47032 B16128.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13946 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (38435) 16777216, degreeTerms% "13946 1;1394\
    7 -1;30976 -1;38399 -1;43924 -1;44970 -1;33713 -2;41332 -2;45238 -2;45504 -2;36448 -1;4244\
    3 -1;45765 -1;46289 -1;39893 -1;45640 -1;45796 -1;45920 -1;42254 -2;46497 -2;46626 -2;4672\
    1 -2;43121 -1;46882 -1;46944 -1;47032 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13947 B16128.33;30976 B16128.50;38399 B16128.51;43924 B16128.52;44970 B16128.53;33713 B16128.1\
    7;41332 B16128.18;45238 B16128.19;45504 B16128.20;33713 B16128.54;41332 B16128.55;45238 B16128\
    .56;45504 B16128.57;36448 B16128.21;42443 B16128.22;45765 B16128.23;46289 B16128.24;39893 B161\
    28.42;45640 B16128.43;45796 B16128.64;45920 B16128.45;42254 B16128.25;46497 B16128.26;46626 B1\
    6128.27;46721 B16128.28;42254 B16128.46;46497 B16128.47;46626 B16128.48;46721 B16128.49;43121 \
    B16128.29;46882 B16128.30;46944 B16128.31;47032 B16128.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13952 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-828921) 67108864, degreeTerms% "13952 1;13957 -\
    1;23098 -1;24037 -1;29449 -2;34246 -2;35972 -1;40235 -1;31567 -1;34496 -1;39656 -2;40729 -2;44\
    495 -1;44699 -1;38401 -1;44974 -1;41282 -2;45497 -2;42394 -1;46283 -1;45643 -1;45924 -1;46459 \
    -2;46722 -2;46860 -1;47033 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13957 B16128.33;23098 B16128.58;24037 B16128.59;29449 B16128.2;34246 B16128.4;29449 B16128.60;\
    34246 B16128.61;35972 B16128.6;40235 B16128.8;31567 B16128.35;34496 B16128.37;39656 B16128.10;\
    40729 B16128.12;39656 B16128.39;40729 B16128.41;44495 B16128.14;44699 B16128.16;38401 B16128.5\
    1;44974 B16128.53;41282 B16128.18;45497 B16128.20;41282 B16128.55;45497 B16128.57;42394 B16128\
    .22;46283 B16128.24;45643 B16128.43;45924 B16128.45;46459 B16128.69;46722 B16128.28;46459 B161\
    28.70;46722 B16128.49;46860 B16128.71;47033 B16128.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13952 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-31919) 2097152, degreeTerms% "13952 1;1395\
    6 -1;23364 -1;24037 -1;31824 -2;34246 -2;39846 -1;40235 -1;31927 -1;34496 -1;40076 -2;4072\
    9 -2;44622 -1;44699 -1;43952 -1;44974 -1;45189 -2;45497 -2;45732 -1;46283 -1;45799 -1;4592\
    4 -1;46627 -2;46722 -2;46945 -1;47033 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13956 B16128.33;23364 B16128.62;24037 B16128.59;31824 B16128.3;34246 B16128.4;31824 B16128.63;\
    34246 B16128.61;39846 B16128.7;40235 B16128.8;31927 B16128.36;34496 B16128.37;40076 B16128.11;\
    40729 B16128.12;40076 B16128.40;40729 B16128.41;44622 B16128.15;44699 B16128.16;43952 B16128.5\
    2;44974 B16128.53;45189 B16128.19;45497 B16128.20;45189 B16128.56;45497 B16128.57;45732 B16128\
    .23;46283 B16128.24;45799 B16128.64;45924 B16128.45;46627 B16128.74;46722 B16128.28;46627 B161\
    28.75;46722 B16128.49;46945 B16128.31;47033 B16128.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13952 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-135187) 33554432, degreeTerms% "13952 1;13955 -\
    1;26232 -1;29449 -1;31824 -1;34246 -1;29947 -1;35972 -1;39846 -1;40235 -1;37166 -1;39656 -1;40\
    076 -1;40729 -1;41498 -1;44495 -1;44622 -1;44699 -1;33667 -1;41282 -1;45189 -1;45497 -1;36420 \
    -1;42394 -1;45732 -1;46283 -1;42228 -1;46459 -1;46627 -1;46722 -1;43091 -1;46860 -1;46945 -1;4\
    7033 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13955 B16128.0;26232 B16128.1;29449 B16128.2;31824 B16128.3;34246 B16128.4;29947 B16128.5;3597\
    2 B16128.6;39846 B16128.7;40235 B16128.8;37166 B16128.9;39656 B16128.10;40076 B16128.11;40729 \
    B16128.12;41498 B16128.13;44495 B16128.14;44622 B16128.15;44699 B16128.16;33667 B16128.17;4128\
    2 B16128.18;45189 B16128.19;45497 B16128.20;36420 B16128.21;42394 B16128.22;45732 B16128.23;46\
    283 B16128.24;42228 B16128.72;46459 B16128.69;46627 B16128.74;46722 B16128.28;43091 B16128.29;\
    46860 B16128.71;46945 B16128.31;47033 B16128.32"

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

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-135187) 33554432, degreeTerms% "13952 1;13955 -\
    1;26232 -1;29449 -1;31824 -1;34246 -1;29947 -1;35972 -1;39846 -1;40235 -1;37166 -1;39656 -1;40\
    076 -1;40729 -1;41498 -1;44495 -1;44622 -1;44699 -1;33667 -1;41282 -1;45189 -1;45497 -1;36420 \
    -1;42394 -1;45732 -1;46283 -1;42228 -1;46459 -1;46627 -1;46722 -1;43091 -1;46860 -1;46945 -1;4\
    7033 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13952 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-328969) 16777216, degreeTerms% "13952 1;13954 -\
    1;30358 -1;31567 -1;31927 -1;34496 -1;37166 -2;39656 -2;40076 -2;40729 -2;41498 -1;44495 -1;44\
    622 -1;44699 -1;39898 -1;45643 -1;45799 -1;45924 -1;42228 -2;46459 -2;46627 -2;46722 -2;43091 \
    -1;46860 -1;46945 -1;47033 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13954 B16128.33;30358 B16128.34;31567 B16128.35;31927 B16128.36;34496 B16128.37;37166 B16\
      128.9;39656 B16128.10;40076 B16128.11;40729 B16128.12;37166 B16128.38;39656 B16128.39;40\
      076 B16128.40;40729 B16128.41;41498 B16128.13;44495 B16128.14;44622 B16128.15;44699 B161\
      28.16;39898 B16128.42;45643 B16128.43;45799 B16128.64;45924 B16128.45;42228 B16128.72;46\
      459 B16128.69;46627 B16128.74;46722 B16128.28;42228 B16128.73;46459 B16128.70;46627 B161\
      28.75;46722 B16128.49;43091 B16128.29;46860 B16128.71;46945 B16128.31;47033 B16128.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13952 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-29249) 33554432, degreeTerms% "13952 1;1395\
    3 -1;30978 -1;38401 -1;43952 -1;44974 -1;33667 -2;41282 -2;45189 -2;45497 -2;36420 -1;4239\
    4 -1;45732 -1;46283 -1;39898 -1;45643 -1;45799 -1;45924 -1;42228 -2;46459 -2;46627 -2;4672\
    2 -2;43091 -1;46860 -1;46945 -1;47033 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13953 B16128.33;30978 B16128.50;38401 B16128.51;43952 B16128.52;44974 B16128.53;33667 B16128.1\
    7;41282 B16128.18;45189 B16128.19;45497 B16128.20;33667 B16128.54;41282 B16128.55;45189 B16128\
    .56;45497 B16128.57;36420 B16128.21;42394 B16128.22;45732 B16128.23;46283 B16128.24;39898 B161\
    28.42;45643 B16128.43;45799 B16128.64;45924 B16128.45;42228 B16128.72;46459 B16128.69;46627 B1\
    6128.74;46722 B16128.28;42228 B16128.73;46459 B16128.70;46627 B16128.75;46722 B16128.49;43091 \
    B16128.29;46860 B16128.71;46945 B16128.31;47033 B16128.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13958 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-386399) 33554432, degreeTerms% "13958 1;13\
    964 -1;23099 -1;24038 -1;29450 -1;34247 -1;29454 -1;34249 -1;35974 -1;40237 -1;31563 -1;34\
    494 -1;39655 -1;40728 -1;39658 -1;40730 -1;44496 -1;44700 -1;38403 -1;44975 -1;41312 -1;45\
    500 -1;41331 -1;45502 -1;42434 -1;46286 -1;45638 -1;45923 -1;46487 -1;46723 -1;46498 -1;46\
    724 -1;46876 -1;47034 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13964 B16128.33;23099 B16128.58;24038 B16128.59;29450 B16128.2;34247 B16128.4;29454 B16128.60;\
    34249 B16128.61;35974 B16128.6;40237 B16128.8;31563 B16128.35;34494 B16128.37;39655 B16128.10;\
    40728 B16128.12;39658 B16128.39;40730 B16128.41;44496 B16128.14;44700 B16128.16;38403 B16128.5\
    1;44975 B16128.53;41312 B16128.18;45500 B16128.20;41331 B16128.55;45502 B16128.57;42434 B16128\
    .22;46286 B16128.24;45638 B16128.43;45923 B16128.45;46487 B16128.69;46723 B16128.28;46498 B161\
    28.47;46724 B16128.49;46876 B16128.71;47034 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13958 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-524445) 67108864, degreeTerms% "13958 1;13\
    963 -1;23365 -1;24038 -1;31830 -1;34247 -1;31845 -1;34249 -1;39848 -1;40237 -1;31923 -1;34\
    494 -1;40075 -1;40728 -1;40078 -1;40730 -1;44624 -1;44700 -1;43953 -1;44975 -1;45219 -1;45\
    500 -1;45237 -1;45502 -1;45759 -1;46286 -1;45788 -1;45923 -1;46627 -1;46723 -1;46628 -1;46\
    724 -1;46946 -1;47034 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13963 B16128.33;23365 B16128.62;24038 B16128.59;31830 B16128.3;34247 B16128.4;31845 B16128.63;\
    34249 B16128.61;39848 B16128.7;40237 B16128.8;31923 B16128.68;34494 B16128.37;40075 B16128.11;\
    40728 B16128.12;40078 B16128.40;40730 B16128.41;44624 B16128.15;44700 B16128.16;43953 B16128.5\
    2;44975 B16128.53;45219 B16128.19;45500 B16128.20;45237 B16128.56;45502 B16128.57;45759 B16128\
    .23;46286 B16128.24;45788 B16128.44;45923 B16128.45;46627 B16128.27;46723 B16128.28;46628 B161\
    28.48;46724 B16128.49;46946 B16128.31;47034 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13958 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-55233) 16777216, degreeTerms% "13958 1;13962 -\
    1;26249 -1;29450 -1;31830 -1;34247 -1;29974 -1;35974 -1;39848 -1;40237 -1;37136 -1;39655 -1;40\
    075 -1;40728 -1;41510 -1;44496 -1;44624 -1;44700 -1;33688 -1;41312 -1;45219 -1;45500 -1;36436 \
    -1;42434 -1;45759 -1;46286 -1;42228 -1;46487 -1;46627 -1;46723 -1;43100 -1;46876 -1;46946 -1;4\
    7034 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13962 B16128.33;26249 B16128.1;29450 B16128.2;31830 B16128.3;34247 B16128.4;29974 B16128.5;359\
    74 B16128.6;39848 B16128.7;40237 B16128.8;37136 B16128.9;39655 B16128.10;40075 B16128.11;4072\
    8 B16128.12;41510 B16128.13;44496 B16128.14;44624 B16128.15;44700 B16128.16;33688 B16128.17;41\
    312 B16128.18;45219 B16128.19;45500 B16128.20;36436 B16128.21;42434 B16128.22;45759 B16128.23;\
    46286 B16128.24;42228 B16128.25;46487 B16128.69;46627 B16128.27;46723 B16128.28;43100 B16128.2\
    9;46876 B16128.71;46946 B16128.31;47034 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13958 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-365199) 67108864, degreeTerms% "13958 1;13\
    961 -1;26270 -1;29454 -1;31845 -1;34249 -1;29974 -1;35974 -1;39848 -1;40237 -1;37187 -1;39\
    658 -1;40078 -1;40730 -1;41510 -1;44496 -1;44624 -1;44700 -1;33716 -1;41331 -1;45237 -1;45\
    502 -1;36436 -1;42434 -1;45759 -1;46286 -1;42255 -1;46498 -1;46628 -1;46724 -1;43100 -1;46\
    876 -1;46946 -1;47034 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13961 B16128.33;26270 B16128.67;29454 B16128.60;31845 B16128.63;34249 B16128.61;29974 B16\
      128.5;35974 B16128.6;39848 B16128.7;40237 B16128.8;37187 B16128.38;39658 B16128.39;4007\
      8 B16128.40;40730 B16128.41;41510 B16128.13;44496 B16128.14;44624 B16128.15;44700 B16128\
      .16;33716 B16128.54;41331 B16128.55;45237 B16128.56;45502 B16128.57;36436 B16128.21;4243\
      4 B16128.22;45759 B16128.23;46286 B16128.24;42255 B16128.73;46498 B16128.47;46628 B16128\
      .48;46724 B16128.49;43100 B16128.29;46876 B16128.71;46946 B16128.31;47034 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13958 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-613971) 67108864, degreeTerms% "13958 1;13\
    960 -1;30337 -1;31563 -1;31923 -1;34494 -1;37136 -1;39655 -1;40075 -1;40728 -1;37187 -1;39\
    658 -1;40078 -1;40730 -1;41510 -1;44496 -1;44624 -1;44700 -1;39895 -1;45638 -1;45788 -1;45\
    923 -1;42228 -1;46487 -1;46627 -1;46723 -1;42255 -1;46498 -1;46628 -1;46724 -1;43100 -1;46\
    876 -1;46946 -1;47034 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13960 B16128.33;30337 B16128.34;31563 B16128.35;31923 B16128.68;34494 B16128.37;37136 B16\
      128.9;39655 B16128.10;40075 B16128.11;40728 B16128.12;37187 B16128.38;39658 B16128.39;40\
      078 B16128.40;40730 B16128.41;41510 B16128.13;44496 B16128.14;44624 B16128.15;44700 B161\
      28.16;39895 B16128.42;45638 B16128.43;45788 B16128.44;45923 B16128.45;42228 B16128.25;46\
      487 B16128.69;46627 B16128.27;46723 B16128.28;42255 B16128.73;46498 B16128.47;46628 B161\
      28.48;46724 B16128.49;43100 B16128.29;46876 B16128.71;46946 B16128.31;47034 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13958 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-258943) 67108864, degreeTerms% "13958 1;13\
    959 -1;30980 -1;38403 -1;43953 -1;44975 -1;33688 -1;41312 -1;45219 -1;45500 -1;33716 -1;41\
    331 -1;45237 -1;45502 -1;36436 -1;42434 -1;45759 -1;46286 -1;39895 -1;45638 -1;45788 -1;45\
    923 -1;42228 -1;46487 -1;46627 -1;46723 -1;42255 -1;46498 -1;46628 -1;46724 -1;43100 -1;46\
    876 -1;46946 -1;47034 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13959 B16128.33;30980 B16128.50;38403 B16128.51;43953 B16128.52;44975 B16128.53;33688 B16128.1\
    7;41312 B16128.18;45219 B16128.19;45500 B16128.20;33716 B16128.54;41331 B16128.55;45237 B16128\
    .56;45502 B16128.57;36436 B16128.21;42434 B16128.22;45759 B16128.23;46286 B16128.24;39895 B161\
    28.42;45638 B16128.43;45788 B16128.44;45923 B16128.45;42228 B16128.25;46487 B16128.69;46627 B1\
    6128.27;46723 B16128.28;42255 B16128.73;46498 B16128.47;46628 B16128.48;46724 B16128.49;43100 \
    B16128.29;46876 B16128.71;46946 B16128.31;47034 B16128.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16176
end
end

/- ENReplay.Batches.Degree.B0253 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16192


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13965 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1241831) 67108864, degreeTerms% "13965 1;13\
    971 -1;23105 -1;24039 -1;29463 -1;34250 -1;29485 -1;34258 -1;35987 -1;40238 -1;31585 -1;34\
    497 -1;39660 -1;40731 -1;39668 -1;40737 -1;44498 -1;44701 -1;38440 -1;44998 -1;41289 -1;45\
    525 -1;41345 -1;45546 -1;42423 -1;46314 -1;45682 -1;45932 -1;46492 -1;46759 -1;46504 -1;46\
    765 -1;46879 -1;47035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13971 B16128.33;23105 B16128.58;24039 B16128.59;29463 B16128.2;34250 B16128.4;29485 B16128.60;\
    34258 B16128.61;35987 B16128.6;40238 B16128.8;31585 B16128.35;34497 B16128.37;39660 B16128.10;\
    40731 B16128.12;39668 B16128.39;40737 B16128.41;44498 B16128.14;44701 B16128.16;38440 B16128.5\
    1;44998 B16128.53;41289 B16128.18;45525 B16128.20;41345 B16128.55;45546 B16128.57;42423 B16128\
    .22;46314 B16128.24;45682 B16128.43;45932 B16128.45;46492 B16128.69;46759 B16128.28;46504 B161\
    28.70;46765 B16128.49;46879 B16128.71;47035 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13965 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-959103) 67108864, degreeTerms% "13965 1;13970 -\
    1;23328 -1;24039 -1;31769 -1;34250 -1;31781 -1;34258 -1;39824 -1;40238 -1;31898 -1;34497 -1;40\
    004 -1;40731 -1;40017 -1;40737 -1;44598 -1;44701 -1;43930 -1;44998 -1;45196 -1;45525 -1;45247 \
    -1;45546 -1;45746 -1;46314 -1;45805 -1;45932 -1;46635 -1;46759 -1;46644 -1;46765 -1;46947 -1;4\
    7035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13970 B16128.33;23328 B16128.62;24039 B16128.59;31769 B16128.3;34250 B16128.4;31781 B1612\
      8.63;34258 B16128.61;39824 B16128.65;40238 B16128.8;31898 B16128.36;34497 B16128.37;4000\
      4 B16128.11;40731 B16128.12;40017 B16128.40;40737 B16128.41;44598 B16128.66;44701 B16128\
      .16;43930 B16128.52;44998 B16128.53;45196 B16128.19;45525 B16128.20;45247 B16128.56;4554\
      6 B16128.57;45746 B16128.23;46314 B16128.24;45805 B16128.44;45932 B16128.45;46635 B16128\
      .27;46759 B16128.28;46644 B16128.48;46765 B16128.49;46947 B16128.31;47035 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13965 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-827915) 67108864, degreeTerms% "13965 1;13969 -\
    1;26237 -1;29463 -1;31769 -1;34250 -1;29961 -1;35987 -1;39824 -1;40238 -1;37150 -1;39660 -1;40\
    004 -1;40731 -1;41522 -1;44498 -1;44598 -1;44701 -1;33695 -1;41289 -1;45196 -1;45525 -1;36439 \
    -1;42423 -1;45746 -1;46314 -1;42243 -1;46492 -1;46635 -1;46759 -1;43114 -1;46879 -1;46947 -1;4\
    7035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13969 B16128.33;26237 B16128.1;29463 B16128.2;31769 B16128.3;34250 B16128.4;29961 B16128.5;359\
    87 B16128.6;39824 B16128.65;40238 B16128.8;37150 B16128.9;39660 B16128.10;40004 B16128.11;4073\
    1 B16128.12;41522 B16128.13;44498 B16128.14;44598 B16128.66;44701 B16128.16;33695 B16128.17;41\
    289 B16128.18;45196 B16128.19;45525 B16128.20;36439 B16128.21;42423 B16128.22;45746 B16128.23;\
    46314 B16128.24;42243 B16128.25;46492 B16128.69;46635 B16128.27;46759 B16128.28;43114 B16128.2\
    9;46879 B16128.71;46947 B16128.31;47035 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13965 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-426075) 33554432, degreeTerms% "13965 1;13968 -\
    1;26276 -1;29485 -1;31781 -1;34258 -1;29961 -1;35987 -1;39824 -1;40238 -1;37202 -1;39668 -1;40\
    017 -1;40737 -1;41522 -1;44498 -1;44598 -1;44701 -1;33737 -1;41345 -1;45247 -1;45546 -1;36439 \
    -1;42423 -1;45746 -1;46314 -1;42272 -1;46504 -1;46644 -1;46765 -1;43114 -1;46879 -1;46947 -1;4\
    7035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13968 B16128.33;26276 B16128.67;29485 B16128.60;31781 B16128.63;34258 B16128.61;29961 B16\
      128.5;35987 B16128.6;39824 B16128.65;40238 B16128.8;37202 B16128.38;39668 B16128.39;4001\
      7 B16128.40;40737 B16128.41;41522 B16128.13;44498 B16128.14;44598 B16128.66;44701 B16128\
      .16;33737 B16128.54;41345 B16128.55;45247 B16128.56;45546 B16128.57;36439 B16128.21;4242\
      3 B16128.22;45746 B16128.23;46314 B16128.24;42272 B16128.73;46504 B16128.70;46644 B16128\
      .48;46765 B16128.49;43114 B16128.29;46879 B16128.71;46947 B16128.31;47035 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13965 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-311327) 33554432, degreeTerms% "13965 1;13967 -\
    1;30359 -1;31585 -1;31898 -1;34497 -1;37150 -1;39660 -1;40004 -1;40731 -1;37202 -1;39668 -1;40\
    017 -1;40737 -1;41522 -1;44498 -1;44598 -1;44701 -1;39941 -1;45682 -1;45805 -1;45932 -1;42243 \
    -1;46492 -1;46635 -1;46759 -1;42272 -1;46504 -1;46644 -1;46765 -1;43114 -1;46879 -1;46947 -1;4\
    7035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13967 B16128.33;30359 B16128.34;31585 B16128.35;31898 B16128.36;34497 B16128.37;37150 B16\
      128.9;39660 B16128.10;40004 B16128.11;40731 B16128.12;37202 B16128.38;39668 B16128.39;40\
      017 B16128.40;40737 B16128.41;41522 B16128.13;44498 B16128.14;44598 B16128.66;44701 B161\
      28.16;39941 B16128.42;45682 B16128.43;45805 B16128.44;45932 B16128.45;42243 B16128.25;46\
      492 B16128.69;46635 B16128.27;46759 B16128.28;42272 B16128.73;46504 B16128.70;46644 B161\
      28.48;46765 B16128.49;43114 B16128.29;46879 B16128.71;46947 B16128.31;47035 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13965 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-812351) 67108864, degreeTerms% "13965 1;13966 -\
    1;31013 -1;38440 -1;43930 -1;44998 -1;33695 -1;41289 -1;45196 -1;45525 -1;33737 -1;41345 -1;45\
    247 -1;45546 -1;36439 -1;42423 -1;45746 -1;46314 -1;39941 -1;45682 -1;45805 -1;45932 -1;42243 \
    -1;46492 -1;46635 -1;46759 -1;42272 -1;46504 -1;46644 -1;46765 -1;43114 -1;46879 -1;46947 -1;4\
    7035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13966 B16128.33;31013 B16128.50;38440 B16128.51;43930 B16128.52;44998 B16128.53;33695 B16128.1\
    7;41289 B16128.18;45196 B16128.19;45525 B16128.20;33737 B16128.54;41345 B16128.55;45247 B16128\
    .56;45546 B16128.57;36439 B16128.21;42423 B16128.22;45746 B16128.23;46314 B16128.24;39941 B161\
    28.42;45682 B16128.43;45805 B16128.44;45932 B16128.45;42243 B16128.25;46492 B16128.69;46635 B1\
    6128.27;46759 B16128.28;42272 B16128.73;46504 B16128.70;46644 B16128.48;46765 B16128.49;43114 \
    B16128.29;46879 B16128.71;46947 B16128.31;47035 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13972 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2760977) 67108864, degreeTerms% "13972 1;13977 \
    -1;23106 -1;24040 -1;29467 -2;34251 -2;35989 -1;40239 -1;31586 -1;34498 -1;39661 -2;40732 -2;4\
    4499 -1;44702 -1;38442 -1;44999 -1;41296 -2;45528 -2;42425 -1;46316 -1;45683 -1;45933 -1;4649\
    4 -2;46760 -2;46880 -1;47036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13977 B16128.33;23106 B16128.58;24040 B16128.59;29467 B16128.2;34251 B16128.4;29467 B16128.60;\
    34251 B16128.61;35989 B16128.6;40239 B16128.8;31586 B16128.35;34498 B16128.37;39661 B16128.10;\
    40732 B16128.12;39661 B16128.39;40732 B16128.41;44499 B16128.14;44702 B16128.16;38442 B16128.5\
    1;44999 B16128.53;41296 B16128.18;45528 B16128.20;41296 B16128.55;45528 B16128.57;42425 B16128\
    .22;46316 B16128.24;45683 B16128.43;45933 B16128.45;46494 B16128.69;46760 B16128.28;46494 B161\
    28.70;46760 B16128.49;46880 B16128.71;47036 B16128.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13972 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-910119) 33554432, degreeTerms% "13972 1;13976 -\
    1;23329 -1;24040 -1;31770 -2;34251 -2;39825 -1;40239 -1;31899 -1;34498 -1;40005 -2;40732 -2;44\
    599 -1;44702 -1;43931 -1;44999 -1;45202 -2;45528 -2;45749 -1;46316 -1;45806 -1;45933 -1;46636 \
    -2;46760 -2;46948 -1;47036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13976 B16128.33;23329 B16128.62;24040 B16128.59;31770 B16128.3;34251 B16128.4;31770 B1612\
      8.63;34251 B16128.61;39825 B16128.65;40239 B16128.8;31899 B16128.36;34498 B16128.37;4000\
      5 B16128.11;40732 B16128.12;40005 B16128.40;40732 B16128.41;44599 B16128.66;44702 B16128\
      .16;43931 B16128.52;44999 B16128.53;45202 B16128.19;45528 B16128.20;45202 B16128.56;4552\
      8 B16128.57;45749 B16128.23;46316 B16128.24;45806 B16128.44;45933 B16128.45;46636 B16128\
      .27;46760 B16128.28;46636 B16128.48;46760 B16128.49;46948 B16128.31;47036 B16128.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13972 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2173747) 67108864, degreeTerms% "13972 1;13\
    975 -1;26243 -1;29467 -1;31770 -1;34251 -1;29964 -1;35989 -1;39825 -1;40239 -1;37158 -1;39\
    661 -1;40005 -1;40732 -1;41524 -1;44499 -1;44599 -1;44702 -1;33702 -1;41296 -1;45202 -1;45\
    528 -1;36441 -1;42425 -1;45749 -1;46316 -1;42252 -1;46494 -1;46636 -1;46760 -1;43115 -1;46\
    880 -1;46948 -1;47036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13975 B16128.0;26243 B16128.1;29467 B16128.2;31770 B16128.3;34251 B16128.4;29964 B16128.5;3598\
    9 B16128.6;39825 B16128.65;40239 B16128.8;37158 B16128.9;39661 B16128.10;40005 B16128.11;4073\
    2 B16128.12;41524 B16128.13;44499 B16128.14;44599 B16128.66;44702 B16128.16;33702 B16128.17;41\
    296 B16128.18;45202 B16128.19;45528 B16128.20;36441 B16128.21;42425 B16128.22;45749 B16128.23;\
    46316 B16128.24;42252 B16128.25;46494 B16128.69;46636 B16128.27;46760 B16128.28;43115 B16128.2\
    9;46880 B16128.71;46948 B16128.31;47036 B16128.32"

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

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2173747) 67108864, degreeTerms% "13972 1;13\
    975 -1;26243 -1;29467 -1;31770 -1;34251 -1;29964 -1;35989 -1;39825 -1;40239 -1;37158 -1;39\
    661 -1;40005 -1;40732 -1;41524 -1;44499 -1;44599 -1;44702 -1;33702 -1;41296 -1;45202 -1;45\
    528 -1;36441 -1;42425 -1;45749 -1;46316 -1;42252 -1;46494 -1;46636 -1;46760 -1;43115 -1;46\
    880 -1;46948 -1;47036 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13972 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1122081) 33554432, degreeTerms% "13972 1;1\
    3974 -1;30360 -1;31586 -1;31899 -1;34498 -1;37158 -2;39661 -2;40005 -2;40732 -2;41524 -1;4\
    4499 -1;44599 -1;44702 -1;39942 -1;45683 -1;45806 -1;45933 -1;42252 -2;46494 -2;46636 -2;4\
    6760 -2;43115 -1;46880 -1;46948 -1;47036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13974 B16128.33;30360 B16128.34;31586 B16128.35;31899 B16128.36;34498 B16128.37;37158 B16\
      128.9;39661 B16128.10;40005 B16128.11;40732 B16128.12;37158 B16128.38;39661 B16128.39;40\
      005 B16128.40;40732 B16128.41;41524 B16128.13;44499 B16128.14;44599 B16128.66;44702 B161\
      28.16;39942 B16128.42;45683 B16128.43;45806 B16128.44;45933 B16128.45;42252 B16128.25;46\
      494 B16128.69;46636 B16128.27;46760 B16128.28;42252 B16128.46;46494 B16128.70;46636 B161\
      28.48;46760 B16128.49;43115 B16128.29;46880 B16128.71;46948 B16128.31;47036 B16128.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13972 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-293747) 8388608, degreeTerms% "13972 1;13973 -\
    1;31014 -1;38442 -1;43931 -1;44999 -1;33702 -2;41296 -2;45202 -2;45528 -2;36441 -1;42425 -1;45\
    749 -1;46316 -1;39942 -1;45683 -1;45806 -1;45933 -1;42252 -2;46494 -2;46636 -2;46760 -2;43115 \
    -1;46880 -1;46948 -1;47036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13973 B16128.33;31014 B16128.50;38442 B16128.51;43931 B16128.52;44999 B16128.53;33702 B16128.1\
    7;41296 B16128.18;45202 B16128.19;45528 B16128.20;33702 B16128.54;41296 B16128.55;45202 B16128\
    .56;45528 B16128.57;36441 B16128.21;42425 B16128.22;45749 B16128.23;46316 B16128.24;39942 B161\
    28.42;45683 B16128.43;45806 B16128.44;45933 B16128.45;42252 B16128.25;46494 B16128.69;46636 B1\
    6128.27;46760 B16128.28;42252 B16128.46;46494 B16128.70;46636 B16128.48;46760 B16128.49;43115 \
    B16128.29;46880 B16128.71;46948 B16128.31;47036 B16128.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13978 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-861295) 67108864, degreeTerms% "13978 1;13\
    984 -1;23107 -1;24041 -1;29468 -1;34253 -1;29486 -1;34260 -1;35991 -1;40241 -1;31587 -1;34\
    500 -1;39662 -1;40733 -1;39669 -1;40739 -1;44500 -1;44703 -1;38431 -1;44993 -1;41298 -1;45\
    531 -1;41347 -1;45549 -1;42431 -1;46320 -1;45677 -1;45934 -1;46497 -1;46761 -1;46506 -1;46\
    766 -1;46882 -1;47037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13984 B16128.33;23107 B16128.58;24041 B16128.59;29468 B16128.2;34253 B16128.4;29486 B16128.60;\
    34260 B16128.61;35991 B16128.6;40241 B16128.8;31587 B16128.35;34500 B16128.37;39662 B16128.10;\
    40733 B16128.12;39669 B16128.39;40739 B16128.41;44500 B16128.14;44703 B16128.16;38431 B16128.5\
    1;44993 B16128.53;41298 B16128.18;45531 B16128.20;41347 B16128.55;45549 B16128.57;42431 B16128\
    .22;46320 B16128.24;45677 B16128.43;45934 B16128.45;46497 B16128.69;46761 B16128.28;46506 B161\
    28.70;46766 B16128.49;46882 B16128.71;47037 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13978 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-986893) 67108864, degreeTerms% "13978 1;13\
    983 -1;23330 -1;24041 -1;31771 -1;34253 -1;31782 -1;34260 -1;39827 -1;40241 -1;31900 -1;34\
    500 -1;40007 -1;40733 -1;40019 -1;40739 -1;44601 -1;44703 -1;43922 -1;44993 -1;45204 -1;45\
    531 -1;45249 -1;45549 -1;45754 -1;46320 -1;45801 -1;45934 -1;46637 -1;46761 -1;46645 -1;46\
    766 -1;46949 -1;47037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13983 B16128.33;23330 B16128.62;24041 B16128.59;31771 B16128.3;34253 B16128.4;31782 B1612\
      8.63;34260 B16128.61;39827 B16128.65;40241 B16128.8;31900 B16128.68;34500 B16128.37;4000\
      7 B16128.11;40733 B16128.12;40019 B16128.40;40739 B16128.41;44601 B16128.66;44703 B16128\
      .16;43922 B16128.52;44993 B16128.53;45204 B16128.19;45531 B16128.20;45249 B16128.56;4554\
      9 B16128.57;45754 B16128.23;46320 B16128.24;45801 B16128.44;45934 B16128.45;46637 B16128\
      .27;46761 B16128.28;46645 B16128.48;46766 B16128.49;46949 B16128.31;47037 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13978 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-103477) 67108864, degreeTerms% "13978 1;13\
    982 -1;26245 -1;29468 -1;31771 -1;34253 -1;29969 -1;35991 -1;39827 -1;40241 -1;37159 -1;39\
    662 -1;40007 -1;40733 -1;41529 -1;44500 -1;44601 -1;44703 -1;33698 -1;41298 -1;45204 -1;45\
    531 -1;36444 -1;42431 -1;45754 -1;46320 -1;42246 -1;46497 -1;46637 -1;46761 -1;43117 -1;46\
    882 -1;46949 -1;47037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13982 B16128.33;26245 B16128.1;29468 B16128.2;31771 B16128.3;34253 B16128.4;29969 B16128.5;359\
    91 B16128.6;39827 B16128.65;40241 B16128.8;37159 B16128.9;39662 B16128.10;40007 B16128.11;4073\
    3 B16128.12;41529 B16128.13;44500 B16128.14;44601 B16128.66;44703 B16128.16;33698 B16128.17;41\
    298 B16128.18;45204 B16128.19;45531 B16128.20;36444 B16128.21;42431 B16128.22;45754 B16128.23;\
    46320 B16128.24;42246 B16128.25;46497 B16128.69;46637 B16128.27;46761 B16128.28;43117 B16128.2\
    9;46882 B16128.71;46949 B16128.31;47037 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13978 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-187975) 16777216, degreeTerms% "13978 1;13\
    981 -1;26278 -1;29486 -1;31782 -1;34260 -1;29969 -1;35991 -1;39827 -1;40241 -1;37203 -1;39\
    669 -1;40019 -1;40739 -1;41529 -1;44500 -1;44601 -1;44703 -1;33723 -1;41347 -1;45249 -1;45\
    549 -1;36444 -1;42431 -1;45754 -1;46320 -1;42264 -1;46506 -1;46645 -1;46766 -1;43117 -1;46\
    882 -1;46949 -1;47037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13981 B16128.33;26278 B16128.67;29486 B16128.60;31782 B16128.63;34260 B16128.61;29969 B16\
      128.5;35991 B16128.6;39827 B16128.65;40241 B16128.8;37203 B16128.38;39669 B16128.39;4001\
      9 B16128.40;40739 B16128.41;41529 B16128.13;44500 B16128.14;44601 B16128.66;44703 B16128\
      .16;33723 B16128.54;41347 B16128.55;45249 B16128.56;45549 B16128.57;36444 B16128.21;4243\
      1 B16128.22;45754 B16128.23;46320 B16128.24;42264 B16128.46;46506 B16128.70;46645 B16128\
      .48;46766 B16128.49;43117 B16128.29;46882 B16128.71;46949 B16128.31;47037 B16128.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16208


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13978 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-614997) 33554432, degreeTerms% "13978 1;13980 -\
    1;30361 -1;31587 -1;31900 -1;34500 -1;37159 -1;39662 -1;40007 -1;40733 -1;37203 -1;39669 -1;40\
    019 -1;40739 -1;41529 -1;44500 -1;44601 -1;44703 -1;39908 -1;45677 -1;45801 -1;45934 -1;42246 \
    -1;46497 -1;46637 -1;46761 -1;42264 -1;46506 -1;46645 -1;46766 -1;43117 -1;46882 -1;46949 -1;4\
    7037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13980 B16128.33;30361 B16128.34;31587 B16128.35;31900 B16128.68;34500 B16128.37;37159 B16\
      128.9;39662 B16128.10;40007 B16128.11;40733 B16128.12;37203 B16128.38;39669 B16128.39;40\
      019 B16128.40;40739 B16128.41;41529 B16128.13;44500 B16128.14;44601 B16128.66;44703 B161\
      28.16;39908 B16128.42;45677 B16128.43;45801 B16128.44;45934 B16128.45;42246 B16128.25;46\
      497 B16128.69;46637 B16128.27;46761 B16128.28;42264 B16128.46;46506 B16128.70;46645 B161\
      28.48;46766 B16128.49;43117 B16128.29;46882 B16128.71;46949 B16128.31;47037 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13978 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-80155) 16777216, degreeTerms% "13978 1;1397\
    9 -1;30988 -1;38431 -1;43922 -1;44993 -1;33698 -1;41298 -1;45204 -1;45531 -1;33723 -1;4134\
    7 -1;45249 -1;45549 -1;36444 -1;42431 -1;45754 -1;46320 -1;39908 -1;45677 -1;45801 -1;4593\
    4 -1;42246 -1;46497 -1;46637 -1;46761 -1;42264 -1;46506 -1;46645 -1;46766 -1;43117 -1;4688\
    2 -1;46949 -1;47037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13979 B16128.33;30988 B16128.50;38431 B16128.51;43922 B16128.52;44993 B16128.53;33698 B16128.1\
    7;41298 B16128.18;45204 B16128.19;45531 B16128.20;33723 B16128.54;41347 B16128.55;45249 B16128\
    .56;45549 B16128.57;36444 B16128.21;42431 B16128.22;45754 B16128.23;46320 B16128.24;39908 B161\
    28.42;45677 B16128.43;45801 B16128.44;45934 B16128.45;42246 B16128.25;46497 B16128.69;46637 B1\
    6128.27;46761 B16128.28;42264 B16128.46;46506 B16128.70;46645 B16128.48;46766 B16128.49;43117 \
    B16128.29;46882 B16128.71;46949 B16128.31;47037 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13985 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-17621) 1048576, degreeTerms% "13985 1;1399\
    1 -1;23108 -1;24042 -1;29464 -1;34254 -1;29473 -1;34261 -1;35984 -1;40242 -1;31588 -1;3450\
    4 -1;39664 -1;40735 -1;39671 -1;40741 -1;44501 -1;44704 -1;38438 -1;45001 -1;41278 -1;4551\
    7 -1;41285 -1;45520 -1;42392 -1;46300 -1;45684 -1;45939 -1;46455 -1;46762 -1;46458 -1;4676\
    7 -1;46859 -1;47038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13991 B16128.33;23108 B16128.58;24042 B16128.59;29464 B16128.2;34254 B16128.4;29473 B16128.60;\
    34261 B16128.61;35984 B16128.6;40242 B16128.8;31588 B16128.35;34504 B16128.37;39664 B16128.10;\
    40735 B16128.12;39671 B16128.39;40741 B16128.41;44501 B16128.14;44704 B16128.16;38438 B16128.5\
    1;45001 B16128.53;41278 B16128.18;45517 B16128.20;41285 B16128.55;45520 B16128.57;42392 B16128\
    .22;46300 B16128.24;45684 B16128.43;45939 B16128.45;46455 B16128.69;46762 B16128.28;46458 B161\
    28.70;46767 B16128.49;46859 B16128.71;47038 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13985 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-305279) 16777216, degreeTerms% "13985 1;13990 -\
    1;23336 -1;24042 -1;31774 -1;34254 -1;31785 -1;34261 -1;39832 -1;40242 -1;31905 -1;34504 -1;40\
    013 -1;40735 -1;40025 -1;40741 -1;44606 -1;44704 -1;43938 -1;45001 -1;45185 -1;45517 -1;45191 \
    -1;45520 -1;45730 -1;46300 -1;45808 -1;45939 -1;46642 -1;46762 -1;46649 -1;46767 -1;46950 -1;4\
    7038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13990 B16128.33;23336 B16128.62;24042 B16128.59;31774 B16128.3;34254 B16128.4;31785 B1612\
      8.63;34261 B16128.61;39832 B16128.65;40242 B16128.8;31905 B16128.36;34504 B16128.37;4001\
      3 B16128.11;40735 B16128.12;40025 B16128.40;40741 B16128.41;44606 B16128.66;44704 B16128\
      .16;43938 B16128.52;45001 B16128.53;45185 B16128.19;45517 B16128.20;45191 B16128.56;4552\
      0 B16128.57;45730 B16128.23;46300 B16128.24;45808 B16128.44;45939 B16128.45;46642 B16128\
      .27;46762 B16128.28;46649 B16128.48;46767 B16128.49;46950 B16128.31;47038 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13985 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1256313) 67108864, degreeTerms% "13985 1;13\
    989 -1;26228 -1;29464 -1;31774 -1;34254 -1;29944 -1;35984 -1;39832 -1;40242 -1;37151 -1;39\
    664 -1;40013 -1;40735 -1;41494 -1;44501 -1;44606 -1;44704 -1;33665 -1;41278 -1;45185 -1;45\
    517 -1;36419 -1;42392 -1;45730 -1;46300 -1;42227 -1;46455 -1;46642 -1;46762 -1;43090 -1;46\
    859 -1;46950 -1;47038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13989 B16128.33;26228 B16128.1;29464 B16128.2;31774 B16128.3;34254 B16128.4;29944 B16128.5;359\
    84 B16128.6;39832 B16128.65;40242 B16128.8;37151 B16128.9;39664 B16128.10;40013 B16128.11;4073\
    5 B16128.12;41494 B16128.13;44501 B16128.14;44606 B16128.66;44704 B16128.16;33665 B16128.17;41\
    278 B16128.18;45185 B16128.19;45517 B16128.20;36419 B16128.21;42392 B16128.22;45730 B16128.23;\
    46300 B16128.24;42227 B16128.72;46455 B16128.69;46642 B16128.27;46762 B16128.28;43090 B16128.2\
    9;46859 B16128.71;46950 B16128.31;47038 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13985 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1115845) 67108864, degreeTerms% "13985 1;13\
    988 -1;26234 -1;29473 -1;31785 -1;34261 -1;29944 -1;35984 -1;39832 -1;40242 -1;37167 -1;39\
    671 -1;40025 -1;40741 -1;41494 -1;44501 -1;44606 -1;44704 -1;33672 -1;41285 -1;45191 -1;45\
    520 -1;36419 -1;42392 -1;45730 -1;46300 -1;42233 -1;46458 -1;46649 -1;46767 -1;43090 -1;46\
    859 -1;46950 -1;47038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13988 B16128.33;26234 B16128.67;29473 B16128.60;31785 B16128.63;34261 B16128.61;29944 B16\
      128.5;35984 B16128.6;39832 B16128.65;40242 B16128.8;37167 B16128.38;39671 B16128.39;4002\
      5 B16128.40;40741 B16128.41;41494 B16128.13;44501 B16128.14;44606 B16128.66;44704 B16128\
      .16;33672 B16128.54;41285 B16128.55;45191 B16128.56;45520 B16128.57;36419 B16128.21;4239\
      2 B16128.22;45730 B16128.23;46300 B16128.24;42233 B16128.73;46458 B16128.70;46649 B16128\
      .48;46767 B16128.49;43090 B16128.29;46859 B16128.71;46950 B16128.31;47038 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13985 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-318519) 16777216, degreeTerms% "13985 1;13987 -\
    1;30362 -1;31588 -1;31905 -1;34504 -1;37151 -1;39664 -1;40013 -1;40735 -1;37167 -1;39671 -1;40\
    025 -1;40741 -1;41494 -1;44501 -1;44606 -1;44704 -1;39936 -1;45684 -1;45808 -1;45939 -1;42227 \
    -1;46455 -1;46642 -1;46762 -1;42233 -1;46458 -1;46649 -1;46767 -1;43090 -1;46859 -1;46950 -1;4\
    7038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13987 B16128.33;30362 B16128.34;31588 B16128.35;31905 B16128.36;34504 B16128.37;37151 B16\
      128.9;39664 B16128.10;40013 B16128.11;40735 B16128.12;37167 B16128.38;39671 B16128.39;40\
      025 B16128.40;40741 B16128.41;41494 B16128.13;44501 B16128.14;44606 B16128.66;44704 B161\
      28.16;39936 B16128.42;45684 B16128.43;45808 B16128.44;45939 B16128.45;42227 B16128.72;46\
      455 B16128.69;46642 B16128.27;46762 B16128.28;42233 B16128.73;46458 B16128.70;46649 B161\
      28.48;46767 B16128.49;43090 B16128.29;46859 B16128.71;46950 B16128.31;47038 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13985 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-996839) 67108864, degreeTerms% "13985 1;13986 -\
    1;30999 -1;38438 -1;43938 -1;45001 -1;33665 -1;41278 -1;45185 -1;45517 -1;33672 -1;41285 -1;45\
    191 -1;45520 -1;36419 -1;42392 -1;45730 -1;46300 -1;39936 -1;45684 -1;45808 -1;45939 -1;42227 \
    -1;46455 -1;46642 -1;46762 -1;42233 -1;46458 -1;46649 -1;46767 -1;43090 -1;46859 -1;46950 -1;4\
    7038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13986 B16128.33;30999 B16128.50;38438 B16128.51;43938 B16128.52;45001 B16128.53;33665 B16128.1\
    7;41278 B16128.18;45185 B16128.19;45517 B16128.20;33672 B16128.54;41285 B16128.55;45191 B16128\
    .56;45520 B16128.57;36419 B16128.21;42392 B16128.22;45730 B16128.23;46300 B16128.24;39936 B161\
    28.42;45684 B16128.43;45808 B16128.44;45939 B16128.45;42227 B16128.72;46455 B16128.69;46642 B1\
    6128.27;46762 B16128.28;42233 B16128.73;46458 B16128.70;46649 B16128.48;46767 B16128.49;43090 \
    B16128.29;46859 B16128.71;46950 B16128.31;47038 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13992 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (485) 16777216, degreeTerms% "13992 1;13998 -1;23\
    109 -1;24043 -1;29465 -1;34255 -1;29487 -1;34264 -1;35988 -1;40244 -1;31577 -1;34501 -1;39663 \
    -1;40734 -1;39673 -1;40743 -1;44502 -1;44705 -1;38441 -1;45002 -1;41291 -1;45527 -1;41346 -1;4\
    5547 -1;42424 -1;46315 -1;45667 -1;45937 -1;46484 -1;46763 -1;46500 -1;46769 -1;46873 -1;4703\
    9 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13998 B16128.33;23109 B16128.58;24043 B16128.59;29465 B16128.2;34255 B16128.4;29487 B16128.60;\
    34264 B16128.61;35988 B16128.6;40244 B16128.8;31577 B16128.35;34501 B16128.37;39663 B16128.10;\
    40734 B16128.12;39673 B16128.39;40743 B16128.41;44502 B16128.14;44705 B16128.16;38441 B16128.5\
    1;45002 B16128.53;41291 B16128.18;45527 B16128.20;41346 B16128.55;45547 B16128.57;42424 B16128\
    .22;46315 B16128.24;45667 B16128.43;45937 B16128.45;46484 B16128.69;46763 B16128.28;46500 B161\
    28.70;46769 B16128.49;46873 B16128.71;47039 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13992 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-517473) 67108864, degreeTerms% "13992 1;13997 -\
    1;23337 -1;24043 -1;31775 -1;34255 -1;31791 -1;34264 -1;39833 -1;40244 -1;31902 -1;34501 -1;40\
    012 -1;40734 -1;40027 -1;40743 -1;44607 -1;44705 -1;43939 -1;45002 -1;45198 -1;45527 -1;45248 \
    -1;45547 -1;45748 -1;46315 -1;45785 -1;45937 -1;46641 -1;46763 -1;46650 -1;46769 -1;46951 -1;4\
    7039 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13997 B16128.33;23337 B16128.62;24043 B16128.59;31775 B16128.3;34255 B16128.4;31791 B1612\
      8.63;34264 B16128.61;39833 B16128.65;40244 B16128.8;31902 B16128.68;34501 B16128.37;4001\
      2 B16128.11;40734 B16128.12;40027 B16128.40;40743 B16128.41;44607 B16128.66;44705 B16128\
      .16;43939 B16128.52;45002 B16128.53;45198 B16128.19;45527 B16128.20;45248 B16128.56;4554\
      7 B16128.57;45748 B16128.23;46315 B16128.24;45785 B16128.44;45937 B16128.45;46641 B16128\
      .27;46763 B16128.28;46650 B16128.48;46769 B16128.49;46951 B16128.31;47039 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13992 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-98463) 33554432, degreeTerms% "13992 1;13996 -\
    1;26238 -1;29465 -1;31775 -1;34255 -1;29962 -1;35988 -1;39833 -1;40244 -1;37129 -1;39663 -1;40\
    012 -1;40734 -1;41502 -1;44502 -1;44607 -1;44705 -1;33686 -1;41291 -1;45198 -1;45527 -1;36433 \
    -1;42424 -1;45748 -1;46315 -1;42226 -1;46484 -1;46641 -1;46763 -1;43096 -1;46873 -1;46951 -1;4\
    7039 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13996 B16128.33;26238 B16128.1;29465 B16128.2;31775 B16128.3;34255 B16128.4;29962 B16128.5;359\
    88 B16128.6;39833 B16128.65;40244 B16128.8;37129 B16128.9;39663 B16128.10;40012 B16128.11;4073\
    4 B16128.12;41502 B16128.13;44502 B16128.14;44607 B16128.66;44705 B16128.16;33686 B16128.17;41\
    291 B16128.18;45198 B16128.19;45527 B16128.20;36433 B16128.21;42424 B16128.22;45748 B16128.23;\
    46315 B16128.24;42226 B16128.25;46484 B16128.69;46641 B16128.27;46763 B16128.28;43096 B16128.2\
    9;46873 B16128.71;46951 B16128.31;47039 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13992 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-98855) 33554432, degreeTerms% "13992 1;13995 -\
    1;26277 -1;29487 -1;31791 -1;34264 -1;29962 -1;35988 -1;39833 -1;40244 -1;37188 -1;39673 -1;40\
    027 -1;40743 -1;41502 -1;44502 -1;44607 -1;44705 -1;33735 -1;41346 -1;45248 -1;45547 -1;36433 \
    -1;42424 -1;45748 -1;46315 -1;42267 -1;46500 -1;46650 -1;46769 -1;43096 -1;46873 -1;46951 -1;4\
    7039 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13995 B16128.33;26277 B16128.67;29487 B16128.60;31791 B16128.63;34264 B16128.61;29962 B16\
      128.5;35988 B16128.6;39833 B16128.65;40244 B16128.8;37188 B16128.38;39673 B16128.39;4002\
      7 B16128.40;40743 B16128.41;41502 B16128.13;44502 B16128.14;44607 B16128.66;44705 B16128\
      .16;33735 B16128.54;41346 B16128.55;45248 B16128.56;45547 B16128.57;36433 B16128.21;4242\
      4 B16128.22;45748 B16128.23;46315 B16128.24;42267 B16128.73;46500 B16128.70;46650 B16128\
      .48;46769 B16128.49;43096 B16128.29;46873 B16128.71;46951 B16128.31;47039 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13992 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (170121) 67108864, degreeTerms% "13992 1;13994 -\
    1;30338 -1;31577 -1;31902 -1;34501 -1;37129 -1;39663 -1;40012 -1;40734 -1;37188 -1;39673 -1;40\
    027 -1;40743 -1;41502 -1;44502 -1;44607 -1;44705 -1;39922 -1;45667 -1;45785 -1;45937 -1;42226 \
    -1;46484 -1;46641 -1;46763 -1;42267 -1;46500 -1;46650 -1;46769 -1;43096 -1;46873 -1;46951 -1;4\
    7039 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13994 B16128.33;30338 B16128.34;31577 B16128.35;31902 B16128.68;34501 B16128.37;37129 B16\
      128.9;39663 B16128.10;40012 B16128.11;40734 B16128.12;37188 B16128.38;39673 B16128.39;40\
      027 B16128.40;40743 B16128.41;41502 B16128.13;44502 B16128.14;44607 B16128.66;44705 B161\
      28.16;39922 B16128.42;45667 B16128.43;45785 B16128.44;45937 B16128.45;42226 B16128.25;46\
      484 B16128.69;46641 B16128.27;46763 B16128.28;42267 B16128.73;46500 B16128.70;46650 B161\
      28.48;46769 B16128.49;43096 B16128.29;46873 B16128.71;46951 B16128.31;47039 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13992 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (235135) 33554432, degreeTerms% "13992 1;13993 -\
    1;31009 -1;38441 -1;43939 -1;45002 -1;33686 -1;41291 -1;45198 -1;45527 -1;33735 -1;41346 -1;45\
    248 -1;45547 -1;36433 -1;42424 -1;45748 -1;46315 -1;39922 -1;45667 -1;45785 -1;45937 -1;42226 \
    -1;46484 -1;46641 -1;46763 -1;42267 -1;46500 -1;46650 -1;46769 -1;43096 -1;46873 -1;46951 -1;4\
    7039 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13993 B16128.33;31009 B16128.50;38441 B16128.51;43939 B16128.52;45002 B16128.53;33686 B16128.1\
    7;41291 B16128.18;45198 B16128.19;45527 B16128.20;33735 B16128.54;41346 B16128.55;45248 B16128\
    .56;45547 B16128.57;36433 B16128.21;42424 B16128.22;45748 B16128.23;46315 B16128.24;39922 B161\
    28.42;45667 B16128.43;45785 B16128.44;45937 B16128.45;42226 B16128.25;46484 B16128.69;46641 B1\
    6128.27;46763 B16128.28;42267 B16128.73;46500 B16128.70;46650 B16128.48;46769 B16128.49;43096 \
    B16128.29;46873 B16128.71;46951 B16128.31;47039 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13999 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1174143) 33554432, degreeTerms% "13999 1;1\
    4005 -1;23110 -1;24044 -1;29469 -1;34257 -1;29478 -1;34262 -1;35990 -1;40246 -1;31578 -1;3\
    4502 -1;39666 -1;40736 -1;39670 -1;40740 -1;44503 -1;44707 -1;38443 -1;45003 -1;41297 -1;4\
    5529 -1;41315 -1;45541 -1;42426 -1;46317 -1;45668 -1;45938 -1;46493 -1;46764 -1;46486 -1;4\
    6768 -1;46875 -1;47040 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14005 B16128.33;23110 B16128.58;24044 B16128.59;29469 B16128.2;34257 B16128.4;29478 B16128.60;\
    34262 B16128.61;35990 B16128.6;40246 B16128.8;31578 B16128.76;34502 B16128.37;39666 B16128.10;\
    40736 B16128.12;39670 B16128.39;40740 B16128.41;44503 B16128.14;44707 B16128.16;38443 B16128.5\
    1;45003 B16128.53;41297 B16128.18;45529 B16128.20;41315 B16128.55;45541 B16128.57;42426 B16128\
    .22;46317 B16128.24;45668 B16128.77;45938 B16128.45;46493 B16128.69;46764 B16128.28;46486 B161\
    28.70;46768 B16128.49;46875 B16128.78;47040 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13999 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-786847) 33554432, degreeTerms% "13999 1;14\
    004 -1;23338 -1;24044 -1;31780 -1;34257 -1;31786 -1;34262 -1;39835 -1;40246 -1;31903 -1;34\
    502 -1;40015 -1;40736 -1;40024 -1;40740 -1;44609 -1;44707 -1;43940 -1;45003 -1;45203 -1;45\
    529 -1;45221 -1;45541 -1;45751 -1;46317 -1;45786 -1;45938 -1;46643 -1;46764 -1;46648 -1;46\
    768 -1;46952 -1;47040 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14004 B16128.33;23338 B16128.62;24044 B16128.59;31780 B16128.3;34257 B16128.4;31786 B1612\
      8.63;34262 B16128.61;39835 B16128.65;40246 B16128.8;31903 B16128.68;34502 B16128.37;4001\
      5 B16128.11;40736 B16128.12;40024 B16128.40;40740 B16128.41;44609 B16128.66;44707 B16128\
      .16;43940 B16128.52;45003 B16128.53;45203 B16128.19;45529 B16128.20;45221 B16128.56;4554\
      1 B16128.57;45751 B16128.23;46317 B16128.24;45786 B16128.79;45938 B16128.45;46643 B16128\
      .27;46764 B16128.28;46648 B16128.48;46768 B16128.49;46952 B16128.31;47040 B16128.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16224


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13999 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (95451) 8388608, degreeTerms% "13999 1;14003 \
    -1;26244 -1;29469 -1;31780 -1;34257 -1;29965 -1;35990 -1;39835 -1;40246 -1;37154 -1;39666 \
    -1;40015 -1;40736 -1;41506 -1;44503 -1;44609 -1;44707 -1;33701 -1;41297 -1;45203 -1;45529 \
    -1;36435 -1;42426 -1;45751 -1;46317 -1;42248 -1;46493 -1;46643 -1;46764 -1;43099 -1;46875 \
    -1;46952 -1;47040 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14003 B16128.33;26244 B16128.1;29469 B16128.2;31780 B16128.3;34257 B16128.4;29965 B16128.5;359\
    90 B16128.6;39835 B16128.65;40246 B16128.8;37154 B16128.9;39666 B16128.10;40015 B16128.11;4073\
    6 B16128.12;41506 B16128.80;44503 B16128.14;44609 B16128.66;44707 B16128.16;33701 B16128.17;41\
    297 B16128.18;45203 B16128.19;45529 B16128.20;36435 B16128.81;42426 B16128.22;45751 B16128.23;\
    46317 B16128.24;42248 B16128.25;46493 B16128.69;46643 B16128.27;46764 B16128.28;43099 B16128.8\
    2;46875 B16128.78;46952 B16128.31;47040 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13999 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (6953) 2097152, degreeTerms% "13999 1;14002 -1;26\
    251 -1;29478 -1;31786 -1;34262 -1;29965 -1;35990 -1;39835 -1;40246 -1;37137 -1;39670 -1;40024 \
    -1;40740 -1;41506 -1;44503 -1;44609 -1;44707 -1;33693 -1;41315 -1;45221 -1;45541 -1;36435 -1;4\
    2426 -1;45751 -1;46317 -1;42235 -1;46486 -1;46648 -1;46768 -1;43099 -1;46875 -1;46952 -1;4704\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14002 B16128.33;26251 B16128.67;29478 B16128.60;31786 B16128.63;34262 B16128.61;29965 B16\
      128.5;35990 B16128.6;39835 B16128.65;40246 B16128.8;37137 B16128.38;39670 B16128.39;4002\
      4 B16128.40;40740 B16128.41;41506 B16128.80;44503 B16128.14;44609 B16128.66;44707 B16128\
      .16;33693 B16128.54;41315 B16128.55;45221 B16128.56;45541 B16128.57;36435 B16128.81;4242\
      6 B16128.22;45751 B16128.23;46317 B16128.24;42235 B16128.46;46486 B16128.70;46648 B16128\
      .48;46768 B16128.49;43099 B16128.82;46875 B16128.78;46952 B16128.31;47040 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13999 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (111841) 16777216, degreeTerms% "13999 1;1400\
    1 -1;30339 -1;31578 -1;31903 -1;34502 -1;37154 -1;39666 -1;40015 -1;40736 -1;37137 -1;3967\
    0 -1;40024 -1;40740 -1;41506 -1;44503 -1;44609 -1;44707 -1;39924 -1;45668 -1;45786 -1;4593\
    8 -1;42248 -1;46493 -1;46643 -1;46764 -1;42235 -1;46486 -1;46648 -1;46768 -1;43099 -1;4687\
    5 -1;46952 -1;47040 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14001 B16128.33;30339 B16128.83;31578 B16128.76;31903 B16128.68;34502 B16128.37;37154 B16\
      128.9;39666 B16128.10;40015 B16128.11;40736 B16128.12;37137 B16128.38;39670 B16128.39;40\
      024 B16128.40;40740 B16128.41;41506 B16128.80;44503 B16128.14;44609 B16128.66;44707 B161\
      28.16;39924 B16128.84;45668 B16128.77;45786 B16128.79;45938 B16128.45;42248 B16128.25;46\
      493 B16128.69;46643 B16128.27;46764 B16128.28;42235 B16128.46;46486 B16128.70;46648 B161\
      28.48;46768 B16128.49;43099 B16128.82;46875 B16128.78;46952 B16128.31;47040 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13999 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-111009) 67108864, degreeTerms% "13999 1;14000 -\
    1;31011 -1;38443 -1;43940 -1;45003 -1;33701 -1;41297 -1;45203 -1;45529 -1;33693 -1;41315 -1;45\
    221 -1;45541 -1;36435 -1;42426 -1;45751 -1;46317 -1;39924 -1;45668 -1;45786 -1;45938 -1;42248 \
    -1;46493 -1;46643 -1;46764 -1;42235 -1;46486 -1;46648 -1;46768 -1;43099 -1;46875 -1;46952 -1;4\
    7040 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14000 B16128.33;31011 B16128.85;38443 B16128.51;43940 B16128.52;45003 B16128.53;33701 B16128.1\
    7;41297 B16128.18;45203 B16128.19;45529 B16128.20;33693 B16128.54;41315 B16128.55;45221 B16128\
    .56;45541 B16128.57;36435 B16128.81;42426 B16128.22;45751 B16128.23;46317 B16128.24;39924 B161\
    28.84;45668 B16128.77;45786 B16128.79;45938 B16128.45;42248 B16128.25;46493 B16128.69;46643 B1\
    6128.27;46764 B16128.28;42235 B16128.46;46486 B16128.70;46648 B16128.48;46768 B16128.49;43099 \
    B16128.82;46875 B16128.78;46952 B16128.31;47040 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14006 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-380589) 33554432, degreeTerms% "14006 1;14011 -\
    1;23111 -1;24045 -1;29488 -2;34271 -2;35997 -1;40252 -1;31589 -1;34510 -1;39675 -2;40745 -2;44\
    505 -1;44708 -1;38428 -1;44992 -1;41352 -2;45558 -2;42453 -1;46331 -1;45675 -1;45940 -1;46507 \
    -2;46770 -2;46883 -1;47041 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14011 B16128.33;23111 B16128.58;24045 B16128.59;29488 B16128.2;34271 B16128.4;29488 B16128.60;\
    34271 B16128.61;35997 B16128.6;40252 B16128.8;31589 B16128.35;34510 B16128.37;39675 B16128.10;\
    40745 B16128.12;39675 B16128.39;40745 B16128.41;44505 B16128.14;44708 B16128.16;38428 B16128.5\
    1;44992 B16128.53;41352 B16128.18;45558 B16128.20;41352 B16128.55;45558 B16128.57;42453 B16128\
    .22;46331 B16128.24;45675 B16128.43;45940 B16128.45;46507 B16128.69;46770 B16128.28;46507 B161\
    28.70;46770 B16128.49;46883 B16128.71;47041 B16128.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14006 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-804323) 67108864, degreeTerms% "14006 1;14010 -\
    1;23339 -1;24045 -1;31792 -2;34271 -2;39844 -1;40252 -1;31906 -1;34510 -1;40040 -2;40745 -2;44\
    620 -1;44708 -1;43921 -1;44992 -1;45256 -2;45558 -2;45770 -1;46331 -1;45800 -1;45940 -1;46651 \
    -2;46770 -2;46953 -1;47041 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14010 B16128.33;23339 B16128.62;24045 B16128.59;31792 B16128.3;34271 B16128.4;31792 B1612\
      8.63;34271 B16128.61;39844 B16128.65;40252 B16128.8;31906 B16128.68;34510 B16128.37;4004\
      0 B16128.11;40745 B16128.12;40040 B16128.40;40745 B16128.41;44620 B16128.66;44708 B16128\
      .16;43921 B16128.52;44992 B16128.53;45256 B16128.19;45558 B16128.20;45256 B16128.56;4555\
      8 B16128.57;45770 B16128.23;46331 B16128.24;45800 B16128.44;45940 B16128.45;46651 B16128\
      .27;46770 B16128.28;46651 B16128.48;46770 B16128.49;46953 B16128.31;47041 B16128.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14006 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (654977) 67108864, degreeTerms% "14006 1;1400\
    9 -1;26281 -1;29488 -1;31792 -1;34271 -1;29987 -1;35997 -1;39844 -1;40252 -1;37204 -1;3967\
    5 -1;40040 -1;40745 -1;41545 -1;44505 -1;44620 -1;44708 -1;33719 -1;41352 -1;45256 -1;4555\
    8 -1;36450 -1;42453 -1;45770 -1;46331 -1;42258 -1;46507 -1;46651 -1;46770 -1;43124 -1;4688\
    3 -1;46953 -1;47041 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14009 B16128.0;26281 B16128.1;29488 B16128.2;31792 B16128.3;34271 B16128.4;29987 B16128.5;3599\
    7 B16128.6;39844 B16128.65;40252 B16128.8;37204 B16128.9;39675 B16128.10;40040 B16128.11;4074\
    5 B16128.12;41545 B16128.13;44505 B16128.14;44620 B16128.66;44708 B16128.16;33719 B16128.17;41\
    352 B16128.18;45256 B16128.19;45558 B16128.20;36450 B16128.21;42453 B16128.22;45770 B16128.23;\
    46331 B16128.24;42258 B16128.25;46507 B16128.69;46651 B16128.27;46770 B16128.28;43124 B16128.2\
    9;46883 B16128.71;46953 B16128.31;47041 B16128.32"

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

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (654977) 67108864, degreeTerms% "14006 1;1400\
    9 -1;26281 -1;29488 -1;31792 -1;34271 -1;29987 -1;35997 -1;39844 -1;40252 -1;37204 -1;3967\
    5 -1;40040 -1;40745 -1;41545 -1;44505 -1;44620 -1;44708 -1;33719 -1;41352 -1;45256 -1;4555\
    8 -1;36450 -1;42453 -1;45770 -1;46331 -1;42258 -1;46507 -1;46651 -1;46770 -1;43124 -1;4688\
    3 -1;46953 -1;47041 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14006 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-10493) 2097152, degreeTerms% "14006 1;1400\
    8 -1;30363 -1;31589 -1;31906 -1;34510 -1;37204 -2;39675 -2;40040 -2;40745 -2;41545 -1;4450\
    5 -1;44620 -1;44708 -1;39901 -1;45675 -1;45800 -1;45940 -1;42258 -2;46507 -2;46651 -2;4677\
    0 -2;43124 -1;46883 -1;46953 -1;47041 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14008 B16128.33;30363 B16128.34;31589 B16128.35;31906 B16128.68;34510 B16128.37;37204 B16\
      128.9;39675 B16128.10;40040 B16128.11;40745 B16128.12;37204 B16128.38;39675 B16128.39;40\
      040 B16128.40;40745 B16128.41;41545 B16128.13;44505 B16128.14;44620 B16128.66;44708 B161\
      28.16;39901 B16128.42;45675 B16128.43;45800 B16128.44;45940 B16128.45;42258 B16128.25;46\
      507 B16128.69;46651 B16128.27;46770 B16128.28;42258 B16128.46;46507 B16128.70;46651 B161\
      28.48;46770 B16128.49;43124 B16128.29;46883 B16128.71;46953 B16128.31;47041 B16128.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14006 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (355425) 16777216, degreeTerms% "14006 1;1400\
    7 -1;30983 -1;38428 -1;43921 -1;44992 -1;33719 -2;41352 -2;45256 -2;45558 -2;36450 -1;4245\
    3 -1;45770 -1;46331 -1;39901 -1;45675 -1;45800 -1;45940 -1;42258 -2;46507 -2;46651 -2;4677\
    0 -2;43124 -1;46883 -1;46953 -1;47041 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14007 B16128.33;30983 B16128.50;38428 B16128.51;43921 B16128.52;44992 B16128.53;33719 B16128.1\
    7;41352 B16128.18;45256 B16128.19;45558 B16128.20;33719 B16128.54;41352 B16128.55;45256 B16128\
    .56;45558 B16128.57;36450 B16128.21;42453 B16128.22;45770 B16128.23;46331 B16128.24;39901 B161\
    28.42;45675 B16128.43;45800 B16128.44;45940 B16128.45;42258 B16128.25;46507 B16128.69;46651 B1\
    6128.27;46770 B16128.28;42258 B16128.46;46507 B16128.70;46651 B16128.48;46770 B16128.49;43124 \
    B16128.29;46883 B16128.71;46953 B16128.31;47041 B16128.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14012 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (33897) 67108864, degreeTerms% "14012 1;1401\
    7 -1;23112 -1;24047 -1;29474 -2;34272 -2;35986 -1;40253 -1;31590 -1;34513 -1;39677 -2;4074\
    7 -2;44506 -1;44709 -1;38430 -1;44996 -1;41287 -2;45523 -2;42398 -1;46304 -1;45678 -1;4594\
    4 -1;46461 -2;46771 -2;46861 -1;47042 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14017 B16128.33;23112 B16128.58;24047 B16128.59;29474 B16128.2;34272 B16128.4;29474 B16128.60;\
    34272 B16128.61;35986 B16128.6;40253 B16128.8;31590 B16128.35;34513 B16128.37;39677 B16128.10;\
    40747 B16128.12;39677 B16128.39;40747 B16128.41;44506 B16128.14;44709 B16128.16;38430 B16128.5\
    1;44996 B16128.53;41287 B16128.18;45523 B16128.20;41287 B16128.55;45523 B16128.57;42398 B16128\
    .22;46304 B16128.24;45678 B16128.43;45944 B16128.45;46461 B16128.69;46771 B16128.28;46461 B161\
    28.70;46771 B16128.49;46861 B16128.71;47042 B16128.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14012 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (100369) 33554432, degreeTerms% "14012 1;14016 -\
    1;23344 -1;24047 -1;31795 -2;34272 -2;39846 -1;40253 -1;31913 -1;34513 -1;40046 -2;40747 -2;44\
    622 -1;44709 -1;43928 -1;44996 -1;45193 -2;45523 -2;45734 -1;46304 -1;45804 -1;45944 -1;46654 \
    -2;46771 -2;46954 -1;47042 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14016 B16128.33;23344 B16128.62;24047 B16128.59;31795 B16128.3;34272 B16128.4;31795 B1612\
      8.63;34272 B16128.61;39846 B16128.65;40253 B16128.8;31913 B16128.68;34513 B16128.37;4004\
      6 B16128.11;40747 B16128.12;40046 B16128.40;40747 B16128.41;44622 B16128.66;44709 B16128\
      .16;43928 B16128.52;44996 B16128.53;45193 B16128.19;45523 B16128.20;45193 B16128.56;4552\
      3 B16128.57;45734 B16128.23;46304 B16128.24;45804 B16128.44;45944 B16128.45;46654 B16128\
      .27;46771 B16128.28;46654 B16128.48;46771 B16128.49;46954 B16128.31;47042 B16128.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14012 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (3619) 33554432, degreeTerms% "14012 1;1401\
    5 -1;26236 -1;29474 -1;31795 -1;34272 -1;29949 -1;35986 -1;39846 -1;40253 -1;37168 -1;3967\
    7 -1;40046 -1;40747 -1;41499 -1;44506 -1;44622 -1;44709 -1;33668 -1;41287 -1;45193 -1;4552\
    3 -1;36421 -1;42398 -1;45734 -1;46304 -1;42230 -1;46461 -1;46654 -1;46771 -1;43092 -1;4686\
    1 -1;46954 -1;47042 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14015 B16128.0;26236 B16128.1;29474 B16128.2;31795 B16128.3;34272 B16128.4;29949 B16128.5;3598\
    6 B16128.6;39846 B16128.65;40253 B16128.8;37168 B16128.9;39677 B16128.10;40046 B16128.11;4074\
    7 B16128.12;41499 B16128.13;44506 B16128.14;44622 B16128.66;44709 B16128.16;33668 B16128.17;41\
    287 B16128.18;45193 B16128.19;45523 B16128.20;36421 B16128.21;42398 B16128.22;45734 B16128.23;\
    46304 B16128.24;42230 B16128.72;46461 B16128.69;46654 B16128.27;46771 B16128.28;43092 B16128.2\
    9;46861 B16128.71;46954 B16128.31;47042 B16128.32"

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

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (3619) 33554432, degreeTerms% "14012 1;1401\
    5 -1;26236 -1;29474 -1;31795 -1;34272 -1;29949 -1;35986 -1;39846 -1;40253 -1;37168 -1;3967\
    7 -1;40046 -1;40747 -1;41499 -1;44506 -1;44622 -1;44709 -1;33668 -1;41287 -1;45193 -1;4552\
    3 -1;36421 -1;42398 -1;45734 -1;46304 -1;42230 -1;46461 -1;46654 -1;46771 -1;43092 -1;4686\
    1 -1;46954 -1;47042 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14012 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (4269) 33554432, degreeTerms% "14012 1;1401\
    4 -1;30364 -1;31590 -1;31913 -1;34513 -1;37168 -2;39677 -2;40046 -2;40747 -2;41499 -1;4450\
    6 -1;44622 -1;44709 -1;39906 -1;45678 -1;45804 -1;45944 -1;42230 -2;46461 -2;46654 -2;4677\
    1 -2;43092 -1;46861 -1;46954 -1;47042 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14014 B16128.33;30364 B16128.34;31590 B16128.35;31913 B16128.68;34513 B16128.37;37168 B16\
      128.9;39677 B16128.10;40046 B16128.11;40747 B16128.12;37168 B16128.38;39677 B16128.39;40\
      046 B16128.40;40747 B16128.41;41499 B16128.13;44506 B16128.14;44622 B16128.66;44709 B161\
      28.16;39906 B16128.42;45678 B16128.43;45804 B16128.44;45944 B16128.45;42230 B16128.72;46\
      461 B16128.69;46654 B16128.27;46771 B16128.28;42230 B16128.73;46461 B16128.70;46654 B161\
      28.48;46771 B16128.49;43092 B16128.29;46861 B16128.71;46954 B16128.31;47042 B16128.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14012 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-62823) 16777216, degreeTerms% "14012 1;14013 -\
    1;30985 -1;38430 -1;43928 -1;44996 -1;33668 -2;41287 -2;45193 -2;45523 -2;36421 -1;42398 -1;45\
    734 -1;46304 -1;39906 -1;45678 -1;45804 -1;45944 -1;42230 -2;46461 -2;46654 -2;46771 -2;43092 \
    -1;46861 -1;46954 -1;47042 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14013 B16128.33;30985 B16128.50;38430 B16128.51;43928 B16128.52;44996 B16128.53;33668 B16128.1\
    7;41287 B16128.18;45193 B16128.19;45523 B16128.20;33668 B16128.54;41287 B16128.55;45193 B16128\
    .56;45523 B16128.57;36421 B16128.21;42398 B16128.22;45734 B16128.23;46304 B16128.24;39906 B161\
    28.42;45678 B16128.43;45804 B16128.44;45944 B16128.45;42230 B16128.72;46461 B16128.69;46654 B1\
    6128.27;46771 B16128.28;42230 B16128.73;46461 B16128.70;46654 B16128.48;46771 B16128.49;43092 \
    B16128.29;46861 B16128.71;46954 B16128.31;47042 B16128.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16224
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16240


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14018 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-11457) 2097152, degreeTerms% "14018 1;1402\
    4 -1;23113 -1;24048 -1;29479 -1;34273 -1;29489 -1;34275 -1;35996 -1;40255 -1;31579 -1;3451\
    1 -1;39676 -1;40746 -1;39679 -1;40748 -1;44507 -1;44710 -1;38432 -1;44997 -1;41317 -1;4554\
    4 -1;41350 -1;45553 -1;42438 -1;46325 -1;45665 -1;45943 -1;46489 -1;46772 -1;46502 -1;4677\
    3 -1;46877 -1;47043 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14024 B16128.33;23113 B16128.58;24048 B16128.59;29479 B16128.2;34273 B16128.4;29489 B16128.60;\
    34275 B16128.61;35996 B16128.6;40255 B16128.8;31579 B16128.35;34511 B16128.37;39676 B16128.10;\
    40746 B16128.12;39679 B16128.39;40748 B16128.41;44507 B16128.14;44710 B16128.16;38432 B16128.5\
    1;44997 B16128.53;41317 B16128.18;45544 B16128.20;41350 B16128.55;45553 B16128.57;42438 B16128\
    .22;46325 B16128.24;45665 B16128.43;45943 B16128.45;46489 B16128.69;46772 B16128.28;46502 B161\
    28.70;46773 B16128.49;46877 B16128.71;47043 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14018 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-417711) 67108864, degreeTerms% "14018 1;14023 -\
    1;23345 -1;24048 -1;31796 -1;34273 -1;31801 -1;34275 -1;39847 -1;40255 -1;31909 -1;34511 -1;40\
    045 -1;40746 -1;40048 -1;40748 -1;44623 -1;44710 -1;43929 -1;44997 -1;45223 -1;45544 -1;45253 \
    -1;45553 -1;45761 -1;46325 -1;45784 -1;45943 -1;46653 -1;46772 -1;46655 -1;46773 -1;46955 -1;4\
    7043 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14023 B16128.33;23345 B16128.62;24048 B16128.59;31796 B16128.3;34273 B16128.4;31801 B1612\
      8.63;34275 B16128.61;39847 B16128.65;40255 B16128.8;31909 B16128.68;34511 B16128.37;4004\
      5 B16128.11;40746 B16128.12;40048 B16128.40;40748 B16128.41;44623 B16128.66;44710 B16128\
      .16;43929 B16128.52;44997 B16128.53;45223 B16128.19;45544 B16128.20;45253 B16128.56;4555\
      3 B16128.57;45761 B16128.23;46325 B16128.24;45784 B16128.44;45943 B16128.45;46653 B16128\
      .27;46772 B16128.28;46655 B16128.48;46773 B16128.49;46955 B16128.31;47043 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14018 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (533859) 33554432, degreeTerms% "14018 1;1402\
    2 -1;26253 -1;29479 -1;31796 -1;34273 -1;29976 -1;35996 -1;39847 -1;40255 -1;37138 -1;3967\
    6 -1;40045 -1;40746 -1;41511 -1;44507 -1;44623 -1;44710 -1;33689 -1;41317 -1;45223 -1;4554\
    4 -1;36437 -1;42438 -1;45761 -1;46325 -1;42229 -1;46489 -1;46653 -1;46772 -1;43101 -1;4687\
    7 -1;46955 -1;47043 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14022 B16128.33;26253 B16128.1;29479 B16128.2;31796 B16128.3;34273 B16128.4;29976 B16128.5;359\
    96 B16128.6;39847 B16128.65;40255 B16128.8;37138 B16128.9;39676 B16128.10;40045 B16128.11;4074\
    6 B16128.12;41511 B16128.13;44507 B16128.14;44623 B16128.66;44710 B16128.16;33689 B16128.17;41\
    317 B16128.18;45223 B16128.19;45544 B16128.20;36437 B16128.21;42438 B16128.22;45761 B16128.23;\
    46325 B16128.24;42229 B16128.25;46489 B16128.69;46653 B16128.27;46772 B16128.28;43101 B16128.2\
    9;46877 B16128.71;46955 B16128.31;47043 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14018 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (10281) 1048576, degreeTerms% "14018 1;14021 \
    -1;26280 -1;29489 -1;31801 -1;34275 -1;29976 -1;35996 -1;39847 -1;40255 -1;37189 -1;39679 \
    -1;40048 -1;40748 -1;41511 -1;44507 -1;44623 -1;44710 -1;33722 -1;41350 -1;45253 -1;45553 \
    -1;36437 -1;42438 -1;45761 -1;46325 -1;42260 -1;46502 -1;46655 -1;46773 -1;43101 -1;46877 \
    -1;46955 -1;47043 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14021 B16128.33;26280 B16128.67;29489 B16128.60;31801 B16128.63;34275 B16128.61;29976 B16\
      128.5;35996 B16128.6;39847 B16128.65;40255 B16128.8;37189 B16128.38;39679 B16128.39;4004\
      8 B16128.40;40748 B16128.41;41511 B16128.13;44507 B16128.14;44623 B16128.66;44710 B16128\
      .16;33722 B16128.54;41350 B16128.55;45253 B16128.56;45553 B16128.57;36437 B16128.21;4243\
      8 B16128.22;45761 B16128.23;46325 B16128.24;42260 B16128.46;46502 B16128.70;46655 B16128\
      .48;46773 B16128.49;43101 B16128.29;46877 B16128.71;46955 B16128.31;47043 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14018 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (54549) 33554432, degreeTerms% "14018 1;1402\
    0 -1;30340 -1;31579 -1;31909 -1;34511 -1;37138 -1;39676 -1;40045 -1;40746 -1;37189 -1;3967\
    9 -1;40048 -1;40748 -1;41511 -1;44507 -1;44623 -1;44710 -1;39903 -1;45665 -1;45784 -1;4594\
    3 -1;42229 -1;46489 -1;46653 -1;46772 -1;42260 -1;46502 -1;46655 -1;46773 -1;43101 -1;4687\
    7 -1;46955 -1;47043 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14020 B16128.33;30340 B16128.34;31579 B16128.35;31909 B16128.68;34511 B16128.37;37138 B16\
      128.9;39676 B16128.10;40045 B16128.11;40746 B16128.12;37189 B16128.38;39679 B16128.39;40\
      048 B16128.40;40748 B16128.41;41511 B16128.13;44507 B16128.14;44623 B16128.66;44710 B161\
      28.16;39903 B16128.42;45665 B16128.43;45784 B16128.44;45943 B16128.45;42229 B16128.25;46\
      489 B16128.69;46653 B16128.27;46772 B16128.28;42260 B16128.46;46502 B16128.70;46655 B161\
      28.48;46773 B16128.49;43101 B16128.29;46877 B16128.71;46955 B16128.31;47043 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14018 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (513903) 67108864, degreeTerms% "14018 1;1401\
    9 -1;30987 -1;38432 -1;43929 -1;44997 -1;33689 -1;41317 -1;45223 -1;45544 -1;33722 -1;4135\
    0 -1;45253 -1;45553 -1;36437 -1;42438 -1;45761 -1;46325 -1;39903 -1;45665 -1;45784 -1;4594\
    3 -1;42229 -1;46489 -1;46653 -1;46772 -1;42260 -1;46502 -1;46655 -1;46773 -1;43101 -1;4687\
    7 -1;46955 -1;47043 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14019 B16128.33;30987 B16128.50;38432 B16128.51;43929 B16128.52;44997 B16128.53;33689 B16128.1\
    7;41317 B16128.18;45223 B16128.19;45544 B16128.20;33722 B16128.54;41350 B16128.55;45253 B16128\
    .56;45553 B16128.57;36437 B16128.21;42438 B16128.22;45761 B16128.23;46325 B16128.24;39903 B161\
    28.42;45665 B16128.43;45784 B16128.44;45943 B16128.45;42229 B16128.25;46489 B16128.69;46653 B1\
    6128.27;46772 B16128.28;42260 B16128.46;46502 B16128.70;46655 B16128.48;46773 B16128.49;43101 \
    B16128.29;46877 B16128.71;46955 B16128.31;47043 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14025 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-523299) 67108864, degreeTerms% "14025 1;14030 -\
    1;23114 -1;24049 -1;29470 -2;34276 -2;35983 -1;40256 -1;31591 -1;34520 -1;39686 -2;40752 -2;44\
    509 -1;44711 -1;38437 -1;45007 -1;41277 -2;45516 -2;42389 -1;46298 -1;45685 -1;45955 -1;46451 \
    -2;46774 -2;46856 -1;47044 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14030 B16128.33;23114 B16128.58;24049 B16128.59;29470 B16128.2;34276 B16128.4;29470 B16128.60;\
    34276 B16128.61;35983 B16128.6;40256 B16128.8;31591 B16128.35;34520 B16128.37;39686 B16128.10;\
    40752 B16128.12;39686 B16128.39;40752 B16128.41;44509 B16128.14;44711 B16128.16;38437 B16128.5\
    1;45007 B16128.53;41277 B16128.18;45516 B16128.20;41277 B16128.55;45516 B16128.57;42389 B16128\
    .22;46298 B16128.24;45685 B16128.43;45955 B16128.45;46451 B16128.69;46774 B16128.28;46451 B161\
    28.70;46774 B16128.49;46856 B16128.71;47044 B16128.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14025 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-44639) 4194304, degreeTerms% "14025 1;1402\
    9 -1;23366 -1;24049 -1;31819 -2;34276 -2;39849 -1;40256 -1;31928 -1;34520 -1;40085 -2;4075\
    2 -2;44626 -1;44711 -1;43968 -1;45007 -1;45184 -2;45516 -2;45728 -1;46298 -1;45811 -1;4595\
    5 -1;46656 -2;46774 -2;46956 -1;47044 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14029 B16128.33;23366 B16128.62;24049 B16128.59;31819 B16128.3;34276 B16128.4;31819 B16128.63;\
    34276 B16128.61;39849 B16128.7;40256 B16128.8;31928 B16128.36;34520 B16128.37;40085 B16128.11;\
    40752 B16128.12;40085 B16128.40;40752 B16128.41;44626 B16128.15;44711 B16128.16;43968 B16128.5\
    2;45007 B16128.53;45184 B16128.19;45516 B16128.20;45184 B16128.56;45516 B16128.57;45728 B16128\
    .23;46298 B16128.24;45811 B16128.44;45955 B16128.45;46656 B16128.74;46774 B16128.28;46656 B161\
    28.75;46774 B16128.49;46956 B16128.31;47044 B16128.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14025 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-184593) 16777216, degreeTerms% "14025 1;14028 -\
    1;26227 -1;29470 -1;31819 -1;34276 -1;29942 -1;35983 -1;39849 -1;40256 -1;37160 -1;39686 -1;40\
    085 -1;40752 -1;41491 -1;44509 -1;44626 -1;44711 -1;33662 -1;41277 -1;45184 -1;45516 -1;36416 \
    -1;42389 -1;45728 -1;46298 -1;42223 -1;46451 -1;46656 -1;46774 -1;43087 -1;46856 -1;46956 -1;4\
    7044 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14028 B16128.0;26227 B16128.1;29470 B16128.2;31819 B16128.3;34276 B16128.4;29942 B16128.5;3598\
    3 B16128.6;39849 B16128.7;40256 B16128.8;37160 B16128.9;39686 B16128.10;40085 B16128.11;40752 \
    B16128.12;41491 B16128.13;44509 B16128.14;44626 B16128.15;44711 B16128.16;33662 B16128.17;4127\
    7 B16128.18;45184 B16128.19;45516 B16128.20;36416 B16128.21;42389 B16128.22;45728 B16128.23;46\
    298 B16128.24;42223 B16128.72;46451 B16128.69;46656 B16128.74;46774 B16128.28;43087 B16128.29;\
    46856 B16128.71;46956 B16128.31;47044 B16128.32"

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

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-184593) 16777216, degreeTerms% "14025 1;14028 -\
    1;26227 -1;29470 -1;31819 -1;34276 -1;29942 -1;35983 -1;39849 -1;40256 -1;37160 -1;39686 -1;40\
    085 -1;40752 -1;41491 -1;44509 -1;44626 -1;44711 -1;33662 -1;41277 -1;45184 -1;45516 -1;36416 \
    -1;42389 -1;45728 -1;46298 -1;42223 -1;46451 -1;46656 -1;46774 -1;43087 -1;46856 -1;46956 -1;4\
    7044 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14025 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-30625) 4194304, degreeTerms% "14025 1;1402\
    7 -1;30365 -1;31591 -1;31928 -1;34520 -1;37160 -2;39686 -2;40085 -2;40752 -2;41491 -1;4450\
    9 -1;44626 -1;44711 -1;39934 -1;45685 -1;45811 -1;45955 -1;42223 -2;46451 -2;46656 -2;4677\
    4 -2;43087 -1;46856 -1;46956 -1;47044 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14027 B16128.33;30365 B16128.34;31591 B16128.35;31928 B16128.36;34520 B16128.37;37160 B16\
      128.9;39686 B16128.10;40085 B16128.11;40752 B16128.12;37160 B16128.38;39686 B16128.39;40\
      085 B16128.40;40752 B16128.41;41491 B16128.13;44509 B16128.14;44626 B16128.15;44711 B161\
      28.16;39934 B16128.42;45685 B16128.43;45811 B16128.44;45955 B16128.45;42223 B16128.72;46\
      451 B16128.69;46656 B16128.74;46774 B16128.28;42223 B16128.73;46451 B16128.70;46656 B161\
      28.75;46774 B16128.49;43087 B16128.29;46856 B16128.71;46956 B16128.31;47044 B16128.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14025 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-423) 32768, degreeTerms% "14025 1;14026 -1;309\
    96 -1;38437 -1;43968 -1;45007 -1;33662 -2;41277 -2;45184 -2;45516 -2;36416 -1;42389 -1;45728 -\
    1;46298 -1;39934 -1;45685 -1;45811 -1;45955 -1;42223 -2;46451 -2;46656 -2;46774 -2;43087 -1;46\
    856 -1;46956 -1;47044 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14026 B16128.33;30996 B16128.50;38437 B16128.51;43968 B16128.52;45007 B16128.53;33662 B16128.1\
    7;41277 B16128.18;45184 B16128.19;45516 B16128.20;33662 B16128.54;41277 B16128.55;45184 B16128\
    .56;45516 B16128.57;36416 B16128.21;42389 B16128.22;45728 B16128.23;46298 B16128.24;39934 B161\
    28.42;45685 B16128.43;45811 B16128.44;45955 B16128.45;42223 B16128.72;46451 B16128.69;46656 B1\
    6128.74;46774 B16128.28;42223 B16128.73;46451 B16128.70;46656 B16128.75;46774 B16128.49;43087 \
    B16128.29;46856 B16128.71;46956 B16128.31;47044 B16128.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14031 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (20635) 67108864, degreeTerms% "14031 1;1403\
    7 -1;23115 -1;24050 -1;29471 -1;34277 -1;29475 -1;34279 -1;35985 -1;40258 -1;31580 -1;3451\
    7 -1;39682 -1;40750 -1;39688 -1;40754 -1;44510 -1;44713 -1;38439 -1;45008 -1;41280 -1;4551\
    9 -1;41286 -1;45521 -1;42393 -1;46301 -1;45669 -1;45954 -1;46454 -1;46775 -1;46457 -1;4677\
    6 -1;46858 -1;47045 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14037 B16128.33;23115 B16128.58;24050 B16128.59;29471 B16128.2;34277 B16128.4;29475 B16128.60;\
    34279 B16128.61;35985 B16128.6;40258 B16128.8;31580 B16128.35;34517 B16128.37;39682 B16128.10;\
    40750 B16128.12;39688 B16128.39;40754 B16128.41;44510 B16128.14;44713 B16128.16;38439 B16128.5\
    1;45008 B16128.53;41280 B16128.18;45519 B16128.20;41286 B16128.55;45521 B16128.57;42393 B16128\
    .22;46301 B16128.24;45669 B16128.43;45954 B16128.45;46454 B16128.69;46775 B16128.28;46457 B161\
    28.70;46776 B16128.49;46858 B16128.71;47045 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14031 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-72221) 67108864, degreeTerms% "14031 1;14036 -\
    1;23367 -1;24050 -1;31820 -1;34277 -1;31825 -1;34279 -1;39850 -1;40258 -1;31924 -1;34517 -1;40\
    081 -1;40750 -1;40087 -1;40754 -1;44627 -1;44713 -1;43969 -1;45008 -1;45187 -1;45519 -1;45192 \
    -1;45521 -1;45731 -1;46301 -1;45792 -1;45954 -1;46657 -1;46775 -1;46658 -1;46776 -1;46957 -1;4\
    7045 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14036 B16128.33;23367 B16128.62;24050 B16128.59;31820 B16128.3;34277 B16128.4;31825 B1612\
      8.63;34279 B16128.61;39850 B16128.65;40258 B16128.8;31924 B16128.68;34517 B16128.37;4008\
      1 B16128.11;40750 B16128.12;40087 B16128.40;40754 B16128.41;44627 B16128.66;44713 B16128\
      .16;43969 B16128.52;45008 B16128.53;45187 B16128.19;45519 B16128.20;45192 B16128.56;4552\
      1 B16128.57;45731 B16128.23;46301 B16128.24;45792 B16128.44;45954 B16128.45;46657 B16128\
      .27;46775 B16128.28;46658 B16128.75;46776 B16128.49;46957 B16128.31;47045 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14031 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (162441) 33554432, degreeTerms% "14031 1;14035 -\
    1;26229 -1;29471 -1;31820 -1;34277 -1;29945 -1;35985 -1;39850 -1;40258 -1;37130 -1;39682 -1;40\
    081 -1;40750 -1;41492 -1;44510 -1;44627 -1;44713 -1;33664 -1;41280 -1;45187 -1;45519 -1;36418 \
    -1;42393 -1;45731 -1;46301 -1;42224 -1;46454 -1;46657 -1;46775 -1;43088 -1;46858 -1;46957 -1;4\
    7045 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14035 B16128.33;26229 B16128.1;29471 B16128.2;31820 B16128.3;34277 B16128.4;29945 B16128.5;359\
    85 B16128.6;39850 B16128.65;40258 B16128.8;37130 B16128.9;39682 B16128.10;40081 B16128.11;4075\
    0 B16128.12;41492 B16128.13;44510 B16128.14;44627 B16128.66;44713 B16128.16;33664 B16128.17;41\
    280 B16128.18;45187 B16128.19;45519 B16128.20;36418 B16128.21;42393 B16128.22;45731 B16128.23;\
    46301 B16128.24;42224 B16128.72;46454 B16128.69;46657 B16128.27;46775 B16128.28;43088 B16128.2\
    9;46858 B16128.71;46957 B16128.31;47045 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14031 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (451383) 67108864, degreeTerms% "14031 1;14034 -\
    1;26235 -1;29475 -1;31825 -1;34279 -1;29945 -1;35985 -1;39850 -1;40258 -1;37163 -1;39688 -1;40\
    087 -1;40754 -1;41492 -1;44510 -1;44627 -1;44713 -1;33671 -1;41286 -1;45192 -1;45521 -1;36418 \
    -1;42393 -1;45731 -1;46301 -1;42231 -1;46457 -1;46658 -1;46776 -1;43088 -1;46858 -1;46957 -1;4\
    7045 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14034 B16128.33;26235 B16128.67;29475 B16128.60;31825 B16128.63;34279 B16128.61;29945 B16\
      128.5;35985 B16128.6;39850 B16128.65;40258 B16128.8;37163 B16128.38;39688 B16128.39;4008\
      7 B16128.40;40754 B16128.41;41492 B16128.13;44510 B16128.14;44627 B16128.66;44713 B16128\
      .16;33671 B16128.54;41286 B16128.55;45192 B16128.56;45521 B16128.57;36418 B16128.21;4239\
      3 B16128.22;45731 B16128.23;46301 B16128.24;42231 B16128.73;46457 B16128.70;46658 B16128\
      .75;46776 B16128.49;43088 B16128.29;46858 B16128.71;46957 B16128.31;47045 B16128.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16240
end
end

/- ENReplay.Batches.Degree.B0254 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16256


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14031 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (415711) 67108864, degreeTerms% "14031 1;1403\
    3 -1;30341 -1;31580 -1;31924 -1;34517 -1;37130 -1;39682 -1;40081 -1;40750 -1;37163 -1;3968\
    8 -1;40087 -1;40754 -1;41492 -1;44510 -1;44627 -1;44713 -1;39920 -1;45669 -1;45792 -1;4595\
    4 -1;42224 -1;46454 -1;46657 -1;46775 -1;42231 -1;46457 -1;46658 -1;46776 -1;43088 -1;4685\
    8 -1;46957 -1;47045 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14033 B16128.33;30341 B16128.34;31580 B16128.35;31924 B16128.68;34517 B16128.37;37130 B16\
      128.9;39682 B16128.10;40081 B16128.11;40750 B16128.12;37163 B16128.38;39688 B16128.39;40\
      087 B16128.40;40754 B16128.41;41492 B16128.13;44510 B16128.14;44627 B16128.66;44713 B161\
      28.16;39920 B16128.42;45669 B16128.43;45792 B16128.44;45954 B16128.45;42224 B16128.72;46\
      454 B16128.69;46657 B16128.27;46775 B16128.28;42231 B16128.73;46457 B16128.70;46658 B161\
      28.75;46776 B16128.49;43088 B16128.29;46858 B16128.71;46957 B16128.31;47045 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14031 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-695147) 67108864, degreeTerms% "14031 1;14032 -\
    1;30998 -1;38439 -1;43969 -1;45008 -1;33664 -1;41280 -1;45187 -1;45519 -1;33671 -1;41286 -1;45\
    192 -1;45521 -1;36418 -1;42393 -1;45731 -1;46301 -1;39920 -1;45669 -1;45792 -1;45954 -1;42224 \
    -1;46454 -1;46657 -1;46775 -1;42231 -1;46457 -1;46658 -1;46776 -1;43088 -1;46858 -1;46957 -1;4\
    7045 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14032 B16128.33;30998 B16128.50;38439 B16128.51;43969 B16128.52;45008 B16128.53;33664 B16128.1\
    7;41280 B16128.18;45187 B16128.19;45519 B16128.20;33671 B16128.54;41286 B16128.55;45192 B16128\
    .56;45521 B16128.57;36418 B16128.21;42393 B16128.22;45731 B16128.23;46301 B16128.24;39920 B161\
    28.42;45669 B16128.43;45792 B16128.44;45954 B16128.45;42224 B16128.72;46454 B16128.69;46657 B1\
    6128.27;46775 B16128.28;42231 B16128.73;46457 B16128.70;46658 B16128.75;46776 B16128.49;43088 \
    B16128.29;46858 B16128.71;46957 B16128.31;47045 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14038 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (187641) 67108864, degreeTerms% "14038 1;1404\
    4 -1;23116 -1;24051 -1;29476 -1;34280 -1;29490 -1;34285 -1;35992 -1;40263 -1;31574 -1;3451\
    4 -1;39681 -1;40749 -1;39693 -1;40756 -1;44512 -1;44715 -1;38444 -1;45009 -1;41310 -1;4554\
    0 -1;41349 -1;45551 -1;42432 -1;46321 -1;45662 -1;45952 -1;46483 -1;46777 -1;46499 -1;4677\
    9 -1;46872 -1;47046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14044 B16128.33;23116 B16128.58;24051 B16128.59;29476 B16128.2;34280 B16128.4;29490 B16128.60;\
    34285 B16128.61;35992 B16128.6;40263 B16128.8;31574 B16128.35;34514 B16128.37;39681 B16128.10;\
    40749 B16128.12;39693 B16128.39;40756 B16128.41;44512 B16128.14;44715 B16128.16;38444 B16128.5\
    1;45009 B16128.53;41310 B16128.18;45540 B16128.20;41349 B16128.55;45551 B16128.57;42432 B16128\
    .22;46321 B16128.24;45662 B16128.43;45952 B16128.45;46483 B16128.69;46777 B16128.28;46499 B161\
    28.70;46779 B16128.49;46872 B16128.71;47046 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14038 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (229697) 33554432, degreeTerms% "14038 1;1404\
    3 -1;23368 -1;24051 -1;31826 -1;34280 -1;31846 -1;34285 -1;39851 -1;40263 -1;31918 -1;3451\
    4 -1;40080 -1;40749 -1;40092 -1;40756 -1;44629 -1;44715 -1;43970 -1;45009 -1;45217 -1;4554\
    0 -1;45252 -1;45551 -1;45757 -1;46321 -1;45781 -1;45952 -1;46656 -1;46777 -1;46659 -1;4677\
    9 -1;46958 -1;47046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14043 B16128.33;23368 B16128.62;24051 B16128.59;31826 B16128.3;34280 B16128.4;31846 B1612\
      8.63;34285 B16128.61;39851 B16128.65;40263 B16128.8;31918 B16128.68;34514 B16128.37;4008\
      0 B16128.11;40749 B16128.12;40092 B16128.40;40756 B16128.41;44629 B16128.66;44715 B16128\
      .16;43970 B16128.52;45009 B16128.53;45217 B16128.19;45540 B16128.20;45252 B16128.56;4555\
      1 B16128.57;45757 B16128.23;46321 B16128.24;45781 B16128.44;45952 B16128.45;46656 B16128\
      .27;46777 B16128.28;46659 B16128.48;46779 B16128.49;46958 B16128.31;47046 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14038 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-465521) 67108864, degreeTerms% "14038 1;14042 -\
    1;26246 -1;29476 -1;31826 -1;34280 -1;29970 -1;35992 -1;39851 -1;40263 -1;37127 -1;39681 -1;40\
    080 -1;40749 -1;41500 -1;44512 -1;44629 -1;44715 -1;33685 -1;41310 -1;45217 -1;45540 -1;36432 \
    -1;42432 -1;45757 -1;46321 -1;42223 -1;46483 -1;46656 -1;46777 -1;43094 -1;46872 -1;46958 -1;4\
    7046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14042 B16128.33;26246 B16128.1;29476 B16128.2;31826 B16128.3;34280 B16128.4;29970 B16128.5;359\
    92 B16128.6;39851 B16128.65;40263 B16128.8;37127 B16128.9;39681 B16128.10;40080 B16128.11;4074\
    9 B16128.12;41500 B16128.13;44512 B16128.14;44629 B16128.66;44715 B16128.16;33685 B16128.17;41\
    310 B16128.18;45217 B16128.19;45540 B16128.20;36432 B16128.21;42432 B16128.22;45757 B16128.23;\
    46321 B16128.24;42223 B16128.25;46483 B16128.69;46656 B16128.27;46777 B16128.28;43094 B16128.2\
    9;46872 B16128.71;46958 B16128.31;47046 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14038 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (2647) 16777216, degreeTerms% "14038 1;14041 \
    -1;26279 -1;29490 -1;31846 -1;34285 -1;29970 -1;35992 -1;39851 -1;40263 -1;37184 -1;39693 \
    -1;40092 -1;40756 -1;41500 -1;44512 -1;44629 -1;44715 -1;33734 -1;41349 -1;45252 -1;45551 \
    -1;36432 -1;42432 -1;45757 -1;46321 -1;42265 -1;46499 -1;46659 -1;46779 -1;43094 -1;46872 \
    -1;46958 -1;47046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14041 B16128.33;26279 B16128.67;29490 B16128.60;31846 B16128.63;34285 B16128.61;29970 B16\
      128.5;35992 B16128.6;39851 B16128.65;40263 B16128.8;37184 B16128.38;39693 B16128.39;4009\
      2 B16128.40;40756 B16128.41;41500 B16128.13;44512 B16128.14;44629 B16128.66;44715 B16128\
      .16;33734 B16128.54;41349 B16128.55;45252 B16128.56;45551 B16128.57;36432 B16128.21;4243\
      2 B16128.22;45757 B16128.23;46321 B16128.24;42265 B16128.73;46499 B16128.70;46659 B16128\
      .48;46779 B16128.49;43094 B16128.29;46872 B16128.71;46958 B16128.31;47046 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14038 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (138241) 16777216, degreeTerms% "14038 1;1404\
    0 -1;30332 -1;31574 -1;31918 -1;34514 -1;37127 -1;39681 -1;40080 -1;40749 -1;37184 -1;3969\
    3 -1;40092 -1;40756 -1;41500 -1;44512 -1;44629 -1;44715 -1;39916 -1;45662 -1;45781 -1;4595\
    2 -1;42223 -1;46483 -1;46656 -1;46777 -1;42265 -1;46499 -1;46659 -1;46779 -1;43094 -1;4687\
    2 -1;46958 -1;47046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14040 B16128.33;30332 B16128.34;31574 B16128.35;31918 B16128.68;34514 B16128.37;37127 B16\
      128.9;39681 B16128.10;40080 B16128.11;40749 B16128.12;37184 B16128.38;39693 B16128.39;40\
      092 B16128.40;40756 B16128.41;41500 B16128.13;44512 B16128.14;44629 B16128.66;44715 B161\
      28.16;39916 B16128.42;45662 B16128.43;45781 B16128.44;45952 B16128.45;42223 B16128.25;46\
      483 B16128.69;46656 B16128.27;46777 B16128.28;42265 B16128.73;46499 B16128.70;46659 B161\
      28.48;46779 B16128.49;43094 B16128.29;46872 B16128.71;46958 B16128.31;47046 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14038 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (101475) 67108864, degreeTerms% "14038 1;1403\
    9 -1;31008 -1;38444 -1;43970 -1;45009 -1;33685 -1;41310 -1;45217 -1;45540 -1;33734 -1;4134\
    9 -1;45252 -1;45551 -1;36432 -1;42432 -1;45757 -1;46321 -1;39916 -1;45662 -1;45781 -1;4595\
    2 -1;42223 -1;46483 -1;46656 -1;46777 -1;42265 -1;46499 -1;46659 -1;46779 -1;43094 -1;4687\
    2 -1;46958 -1;47046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14039 B16128.33;31008 B16128.50;38444 B16128.51;43970 B16128.52;45009 B16128.53;33685 B16128.1\
    7;41310 B16128.18;45217 B16128.19;45540 B16128.20;33734 B16128.54;41349 B16128.55;45252 B16128\
    .56;45551 B16128.57;36432 B16128.21;42432 B16128.22;45757 B16128.23;46321 B16128.24;39916 B161\
    28.42;45662 B16128.43;45781 B16128.44;45952 B16128.45;42223 B16128.25;46483 B16128.69;46656 B1\
    6128.27;46777 B16128.28;42265 B16128.73;46499 B16128.70;46659 B16128.48;46779 B16128.49;43094 \
    B16128.29;46872 B16128.71;46958 B16128.31;47046 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14045 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-548491) 16777216, degreeTerms% "14045 1;14050 -\
    1;23117 -1;24052 -1;29480 -2;34282 -2;35994 -1;40264 -1;31575 -1;34515 -1;39684 -2;40751 -2;44\
    514 -1;44716 -1;38445 -1;45010 -1;41316 -2;45542 -2;42433 -1;46322 -1;45663 -1;45953 -1;46485 \
    -2;46778 -2;46874 -1;47047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14050 B16128.33;23117 B16128.58;24052 B16128.59;29480 B16128.2;34282 B16128.4;29480 B16128.60;\
    34282 B16128.61;35994 B16128.6;40264 B16128.8;31575 B16128.35;34515 B16128.37;39684 B16128.10;\
    40751 B16128.12;39684 B16128.39;40751 B16128.41;44514 B16128.14;44716 B16128.16;38445 B16128.5\
    1;45010 B16128.53;41316 B16128.18;45542 B16128.20;41316 B16128.55;45542 B16128.57;42433 B16128\
    .22;46322 B16128.24;45663 B16128.43;45953 B16128.45;46485 B16128.69;46778 B16128.28;46485 B161\
    28.70;46778 B16128.49;46874 B16128.71;47047 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14045 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2343969) 67108864, degreeTerms% "14045 1;14049 \
    -1;23369 -1;24052 -1;31831 -2;34282 -2;39853 -1;40264 -1;31919 -1;34515 -1;40083 -2;40751 -2;4\
    4631 -1;44716 -1;43971 -1;45010 -1;45222 -2;45542 -2;45758 -1;46322 -1;45782 -1;45953 -1;4665\
    8 -2;46778 -2;46959 -1;47047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14049 B16128.33;23369 B16128.62;24052 B16128.59;31831 B16128.3;34282 B16128.4;31831 B1612\
      8.63;34282 B16128.61;39853 B16128.65;40264 B16128.8;31919 B16128.68;34515 B16128.37;4008\
      3 B16128.11;40751 B16128.12;40083 B16128.40;40751 B16128.41;44631 B16128.66;44716 B16128\
      .16;43971 B16128.52;45010 B16128.53;45222 B16128.19;45542 B16128.20;45222 B16128.56;4554\
      2 B16128.57;45758 B16128.23;46322 B16128.24;45782 B16128.44;45953 B16128.45;46658 B16128\
      .27;46778 B16128.28;46658 B16128.48;46778 B16128.49;46959 B16128.31;47047 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14045 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-31739) 1048576, degreeTerms% "14045 1;1404\
    8 -1;26252 -1;29480 -1;31831 -1;34282 -1;29972 -1;35994 -1;39853 -1;40264 -1;37133 -1;3968\
    4 -1;40083 -1;40751 -1;41504 -1;44514 -1;44631 -1;44716 -1;33692 -1;41316 -1;45222 -1;4554\
    2 -1;36434 -1;42433 -1;45758 -1;46322 -1;42231 -1;46485 -1;46658 -1;46778 -1;43097 -1;4687\
    4 -1;46959 -1;47047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14048 B16128.0;26252 B16128.1;29480 B16128.2;31831 B16128.3;34282 B16128.4;29972 B16128.5;3599\
    4 B16128.6;39853 B16128.65;40264 B16128.8;37133 B16128.9;39684 B16128.10;40083 B16128.11;4075\
    1 B16128.12;41504 B16128.13;44514 B16128.14;44631 B16128.66;44716 B16128.16;33692 B16128.17;41\
    316 B16128.18;45222 B16128.19;45542 B16128.20;36434 B16128.21;42433 B16128.22;45758 B16128.23;\
    46322 B16128.24;42231 B16128.25;46485 B16128.69;46658 B16128.27;46778 B16128.28;43097 B16128.2\
    9;46874 B16128.71;46959 B16128.31;47047 B16128.32"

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
noncomputable def row11 : WeightedRow := ⟨mkRat (-31739) 1048576, degreeTerms% "14045 1;1404\
    8 -1;26252 -1;29480 -1;31831 -1;34282 -1;29972 -1;35994 -1;39853 -1;40264 -1;37133 -1;3968\
    4 -1;40083 -1;40751 -1;41504 -1;44514 -1;44631 -1;44716 -1;33692 -1;41316 -1;45222 -1;4554\
    2 -1;36434 -1;42433 -1;45758 -1;46322 -1;42231 -1;46485 -1;46658 -1;46778 -1;43097 -1;4687\
    4 -1;46959 -1;47047 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14045 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-792041) 33554432, degreeTerms% "14045 1;14047 \
    -1;30333 -1;31575 -1;31919 -1;34515 -1;37133 -2;39684 -2;40083 -2;40751 -2;41504 -1;44514 -1;4\
    4631 -1;44716 -1;39917 -1;45663 -1;45782 -1;45953 -1;42231 -2;46485 -2;46658 -2;46778 -2;4309\
    7 -1;46874 -1;46959 -1;47047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14047 B16128.33;30333 B16128.34;31575 B16128.35;31919 B16128.68;34515 B16128.37;37133 B16\
      128.9;39684 B16128.10;40083 B16128.11;40751 B16128.12;37133 B16128.38;39684 B16128.39;40\
      083 B16128.40;40751 B16128.41;41504 B16128.13;44514 B16128.14;44631 B16128.66;44716 B161\
      28.16;39917 B16128.42;45663 B16128.43;45782 B16128.44;45953 B16128.45;42231 B16128.25;46\
      485 B16128.69;46658 B16128.27;46778 B16128.28;42231 B16128.46;46485 B16128.70;46658 B161\
      28.48;46778 B16128.49;43097 B16128.29;46874 B16128.71;46959 B16128.31;47047 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14045 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2190297) 67108864, degreeTerms% "14045 1;1\
    4046 -1;31010 -1;38445 -1;43971 -1;45010 -1;33692 -2;41316 -2;45222 -2;45542 -2;36434 -1;4\
    2433 -1;45758 -1;46322 -1;39917 -1;45663 -1;45782 -1;45953 -1;42231 -2;46485 -2;46658 -2;4\
    6778 -2;43097 -1;46874 -1;46959 -1;47047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14046 B16128.33;31010 B16128.50;38445 B16128.51;43971 B16128.52;45010 B16128.53;33692 B16128.1\
    7;41316 B16128.18;45222 B16128.19;45542 B16128.20;33692 B16128.54;41316 B16128.55;45222 B16128\
    .56;45542 B16128.57;36434 B16128.21;42433 B16128.22;45758 B16128.23;46322 B16128.24;39917 B161\
    28.42;45663 B16128.43;45782 B16128.44;45953 B16128.45;42231 B16128.25;46485 B16128.69;46658 B1\
    6128.27;46778 B16128.28;42231 B16128.46;46485 B16128.70;46658 B16128.48;46778 B16128.49;43097 \
    B16128.29;46874 B16128.71;46959 B16128.31;47047 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14051 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1675313) 67108864, degreeTerms% "14051 1;1\
    4056 -1;23118 -1;24053 -1;29582 -2;34286 -2;36105 -1;40265 -1;31592 -1;34521 -1;39696 -2;4\
    0758 -2;44518 -1;44717 -1;38683 -1;45011 -1;41767 -2;45561 -2;43036 -1;46332 -1;45686 -1;4\
    5956 -1;46508 -2;46780 -2;46972 -1;47110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14056 B16128.86;23118 B16128.87;24053 B16128.88;29582 B16128.89;34286 B16128.90;29582 B16\
      128.91;34286 B16128.92;36105 B16128.93;40265 B16128.94;31592 B16128.95;34521 B16128.96;3\
      9696 B16128.97;40758 B16128.98;39696 B16128.99;40758 B16128.100;44518 B16128.101;44717 B\
      16128.102;38683 B16128.103;45011 B16128.104;41767 B16128.105;45561 B16128.106;41767 B161\
      28.107;45561 B16128.108;43036 B16128.109;46332 B16128.110;45686 B16128.111;45956 B16128.\
      112;46508 B16128.113;46780 B16128.114;46508 B16128.115;46780 B16128.116;46972 B16128.117\
      \x3b47110 B16128.118"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14051 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1420891) 67108864, degreeTerms% "14051 1;1\
    4055 -1;23370 -1;24053 -1;31847 -2;34286 -2;39855 -1;40265 -1;31929 -1;34521 -1;40095 -2;4\
    0758 -2;44635 -1;44717 -1;43982 -1;45011 -1;45369 -2;45561 -2;46271 -1;46332 -1;45812 -1;4\
    5956 -1;46660 -2;46780 -2;47048 -1;47110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14055 B16128.86;23370 B16128.119;24053 B16128.88;31847 B16128.120;34286 B16128.90;31847 B16128\
    .121;34286 B16128.92;39855 B16128.122;40265 B16128.94;31929 B16128.123;34521 B16128.96;40095 B\
    16128.124;40758 B16128.98;40095 B16128.125;40758 B16128.100;44635 B16128.126;44717 B16128.102;\
    43982 B16128.127;45011 B16128.104;45369 B16128.128;45561 B16128.106;45369 B16128.129;45561 B16\
    128.108;46271 B16128.130;46332 B16128.110;45812 B16128.131;45956 B16128.112;46660 B16128.132;4\
    6780 B16128.114;46660 B16128.133;46780 B16128.116;47048 B16128.134;47110 B16128.118"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16272


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14051 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-590265) 33554432, degreeTerms% "14051 1;14054 -\
    1;26955 -1;29582 -1;31847 -1;34286 -1;33922 -1;36105 -1;39855 -1;40265 -1;38747 -1;39696 -1;40\
    095 -1;40758 -1;44229 -1;44518 -1;44635 -1;44717 -1;39686 -1;41767 -1;45369 -1;45561 -1;42444 \
    -1;43036 -1;46271 -1;46332 -1;46451 -1;46508 -1;46660 -1;46780 -1;46884 -1;46972 -1;47048 -1;4\
    7110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14054 B16128.135;26955 B16128.136;29582 B16128.89;31847 B16128.120;34286 B16128.90;33922 \
      B16128.137;36105 B16128.93;39855 B16128.122;40265 B16128.94;38747 B16128.138;39696 B1612\
      8.97;40095 B16128.124;40758 B16128.98;44229 B16128.139;44518 B16128.101;44635 B16128.126\
      \x3b44717 B16128.102;39686 B16128.140;41767 B16128.105;45369 B16128.128;45561 B16128.106\
      \x3b42444 B16128.141;43036 B16128.109;46271 B16128.130;46332 B16128.110;46451 B16128.142\
      \x3b46508 B16128.113;46660 B16128.132;46780 B16128.114;46884 B16128.143;46972 B16128.117\
      \x3b47048 B16128.134;47110 B16128.118"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-590265) 33554432, degreeTerms% "14051 1;14054 -\
    1;26955 -1;29582 -1;31847 -1;34286 -1;33922 -1;36105 -1;39855 -1;40265 -1;38747 -1;39696 -1;40\
    095 -1;40758 -1;44229 -1;44518 -1;44635 -1;44717 -1;39686 -1;41767 -1;45369 -1;45561 -1;42444 \
    -1;43036 -1;46271 -1;46332 -1;46451 -1;46508 -1;46660 -1;46780 -1;46884 -1;46972 -1;47048 -1;4\
    7110 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14051 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-651439) 33554432, degreeTerms% "14051 1;14053 -\
    1;30803 -1;31592 -1;31929 -1;34521 -1;38747 -2;39696 -2;40095 -2;40758 -2;44229 -1;44518 -1;44\
    635 -1;44717 -1;44387 -1;45686 -1;45812 -1;45956 -1;46451 -2;46508 -2;46660 -2;46780 -2;46884 \
    -1;46972 -1;47048 -1;47110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14053 B16128.86;30803 B16128.144;31592 B16128.95;31929 B16128.123;34521 B16128.96;38747 B\
      16128.138;39696 B16128.97;40095 B16128.124;40758 B16128.98;38747 B16128.145;39696 B16128\
      .99;40095 B16128.125;40758 B16128.100;44229 B16128.139;44518 B16128.101;44635 B16128.126\
      \x3b44717 B16128.102;44387 B16128.146;45686 B16128.111;45812 B16128.131;45956 B16128.112\
      \x3b46451 B16128.142;46508 B16128.113;46660 B16128.132;46780 B16128.114;46451 B16128.147\
      \x3b46508 B16128.115;46660 B16128.133;46780 B16128.116;46884 B16128.143;46972 B16128.117\
      \x3b47048 B16128.134;47110 B16128.118"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14051 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1021387) 67108864, degreeTerms% "14051 1;14052 \
    -1;37906 -1;38683 -1;43982 -1;45011 -1;39686 -2;41767 -2;45369 -2;45561 -2;42444 -1;43036 -1;4\
    6271 -1;46332 -1;44387 -1;45686 -1;45812 -1;45956 -1;46451 -2;46508 -2;46660 -2;46780 -2;4688\
    4 -1;46972 -1;47048 -1;47110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14052 B16128.86;37906 B16128.148;38683 B16128.103;43982 B16128.127;45011 B16128.104;39686 B161\
    28.140;41767 B16128.105;45369 B16128.128;45561 B16128.106;39686 B16128.149;41767 B16128.107;45\
    369 B16128.129;45561 B16128.108;42444 B16128.141;43036 B16128.109;46271 B16128.130;46332 B1612\
    8.110;44387 B16128.146;45686 B16128.111;45812 B16128.131;45956 B16128.112;46451 B16128.142;465\
    08 B16128.113;46660 B16128.132;46780 B16128.114;46451 B16128.147;46508 B16128.115;46660 B16128\
    .133;46780 B16128.116;46884 B16128.143;46972 B16128.117;47048 B16128.134;47110 B16128.118"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14057 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1130991) 67108864, degreeTerms% "14057 1;14\
    063 -1;23119 -1;24054 -1;29570 -1;34287 -1;29583 -1;34288 -1;36096 -1;40266 -1;31594 -1;34\
    523 -1;39697 -1;40759 -1;39699 -1;40761 -1;44519 -1;44718 -1;38673 -1;45013 -1;41731 -1;45\
    563 -1;41744 -1;45564 -1;43021 -1;46334 -1;45689 -1;45959 -1;46510 -1;46782 -1;46512 -1;46\
    784 -1;46973 -1;47111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14063 B16128.86;23119 B16128.87;24054 B16128.88;29570 B16128.89;34287 B16128.90;29583 B16\
      128.91;34288 B16128.92;36096 B16128.93;40266 B16128.94;31594 B16128.95;34523 B16128.96;3\
      9697 B16128.97;40759 B16128.98;39699 B16128.99;40761 B16128.100;44519 B16128.101;44718 B\
      16128.102;38673 B16128.103;45013 B16128.104;41731 B16128.105;45563 B16128.106;41744 B161\
      28.107;45564 B16128.108;43021 B16128.109;46334 B16128.150;45689 B16128.111;45959 B16128.\
      112;46510 B16128.113;46782 B16128.114;46512 B16128.115;46784 B16128.116;46973 B16128.117\
      \x3b47111 B16128.118"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14057 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1122117) 67108864, degreeTerms% "14057 1;14\
    062 -1;23374 -1;24054 -1;31852 -1;34287 -1;31853 -1;34288 -1;39856 -1;40266 -1;31934 -1;34\
    523 -1;40100 -1;40759 -1;40102 -1;40761 -1;44636 -1;44718 -1;43987 -1;45013 -1;45349 -1;45\
    563 -1;45357 -1;45564 -1;46258 -1;46334 -1;45814 -1;45959 -1;46661 -1;46782 -1;46663 -1;46\
    784 -1;47049 -1;47111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14062 B16128.86;23374 B16128.119;24054 B16128.88;31852 B16128.120;34287 B16128.90;31853 B16128\
    .121;34288 B16128.92;39856 B16128.122;40266 B16128.94;31934 B16128.123;34523 B16128.96;40100 B\
    16128.124;40759 B16128.98;40102 B16128.125;40761 B16128.100;44636 B16128.126;44718 B16128.102;\
    43987 B16128.127;45013 B16128.104;45349 B16128.128;45563 B16128.106;45357 B16128.129;45564 B16\
    128.108;46258 B16128.130;46334 B16128.150;45814 B16128.131;45959 B16128.112;46661 B16128.132;4\
    6782 B16128.114;46663 B16128.133;46784 B16128.116;47049 B16128.134;47111 B16128.118"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14057 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-726503) 67108864, degreeTerms% "14057 1;14061 -\
    1;26910 -1;29570 -1;31852 -1;34287 -1;33894 -1;36096 -1;39856 -1;40266 -1;38748 -1;39697 -1;40\
    100 -1;40759 -1;44230 -1;44519 -1;44636 -1;44718 -1;39614 -1;41731 -1;45349 -1;45563 -1;42408 \
    -1;43021 -1;46258 -1;46334 -1;46452 -1;46510 -1;46661 -1;46782 -1;46885 -1;46973 -1;47049 -1;4\
    7111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14061 B16128.86;26910 B16128.136;29570 B16128.89;31852 B16128.120;34287 B16128.90;33894 B16128\
    .137;36096 B16128.93;39856 B16128.122;40266 B16128.94;38748 B16128.138;39697 B16128.97;40100 B\
    16128.124;40759 B16128.98;44230 B16128.139;44519 B16128.101;44636 B16128.126;44718 B16128.102;\
    39614 B16128.140;41731 B16128.105;45349 B16128.128;45563 B16128.106;42408 B16128.141;43021 B16\
    128.109;46258 B16128.130;46334 B16128.150;46452 B16128.142;46510 B16128.113;46661 B16128.132;4\
    6782 B16128.114;46885 B16128.143;46973 B16128.117;47049 B16128.134;47111 B16128.118"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14057 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-312633) 16777216, degreeTerms% "14057 1;14060 -\
    1;26956 -1;29583 -1;31853 -1;34288 -1;33894 -1;36096 -1;39856 -1;40266 -1;38750 -1;39699 -1;40\
    102 -1;40761 -1;44230 -1;44519 -1;44636 -1;44718 -1;39682 -1;41744 -1;45357 -1;45564 -1;42408 \
    -1;43021 -1;46258 -1;46334 -1;46454 -1;46512 -1;46663 -1;46784 -1;46885 -1;46973 -1;47049 -1;4\
    7111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14060 B16128.86;26956 B16128.151;29583 B16128.91;31853 B16128.121;34288 B16128.92;33894 B\
      16128.137;36096 B16128.93;39856 B16128.122;40266 B16128.94;38750 B16128.145;39699 B16128\
      .99;40102 B16128.125;40761 B16128.100;44230 B16128.139;44519 B16128.101;44636 B16128.126\
      \x3b44718 B16128.102;39682 B16128.149;41744 B16128.107;45357 B16128.129;45564 B16128.108\
      \x3b42408 B16128.141;43021 B16128.109;46258 B16128.130;46334 B16128.150;46454 B16128.147\
      \x3b46512 B16128.115;46663 B16128.133;46784 B16128.116;46885 B16128.143;46973 B16128.117\
      \x3b47049 B16128.134;47111 B16128.118"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14057 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-210263) 16777216, degreeTerms% "14057 1;14059 -\
    1;30804 -1;31594 -1;31934 -1;34523 -1;38748 -1;39697 -1;40100 -1;40759 -1;38750 -1;39699 -1;40\
    102 -1;40761 -1;44230 -1;44519 -1;44636 -1;44718 -1;44388 -1;45689 -1;45814 -1;45959 -1;46452 \
    -1;46510 -1;46661 -1;46782 -1;46454 -1;46512 -1;46663 -1;46784 -1;46885 -1;46973 -1;47049 -1;4\
    7111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14059 B16128.86;30804 B16128.144;31594 B16128.95;31934 B16128.123;34523 B16128.96;38748 B\
      16128.138;39697 B16128.97;40100 B16128.124;40759 B16128.98;38750 B16128.145;39699 B16128\
      .99;40102 B16128.125;40761 B16128.100;44230 B16128.139;44519 B16128.101;44636 B16128.126\
      \x3b44718 B16128.102;44388 B16128.146;45689 B16128.111;45814 B16128.131;45959 B16128.112\
      \x3b46452 B16128.142;46510 B16128.113;46661 B16128.132;46782 B16128.114;46454 B16128.147\
      \x3b46512 B16128.115;46663 B16128.133;46784 B16128.116;46885 B16128.143;46973 B16128.117\
      \x3b47049 B16128.134;47111 B16128.118"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14057 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1061791) 67108864, degreeTerms% "14057 1;14\
    058 -1;37899 -1;38673 -1;43987 -1;45013 -1;39614 -1;41731 -1;45349 -1;45563 -1;39682 -1;41\
    744 -1;45357 -1;45564 -1;42408 -1;43021 -1;46258 -1;46334 -1;44388 -1;45689 -1;45814 -1;45\
    959 -1;46452 -1;46510 -1;46661 -1;46782 -1;46454 -1;46512 -1;46663 -1;46784 -1;46885 -1;46\
    973 -1;47049 -1;47111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14058 B16128.86;37899 B16128.148;38673 B16128.103;43987 B16128.127;45013 B16128.104;39614 B161\
    28.140;41731 B16128.105;45349 B16128.128;45563 B16128.106;39682 B16128.149;41744 B16128.107;45\
    357 B16128.129;45564 B16128.108;42408 B16128.141;43021 B16128.109;46258 B16128.130;46334 B1612\
    8.150;44388 B16128.146;45689 B16128.111;45814 B16128.131;45959 B16128.112;46452 B16128.142;465\
    10 B16128.113;46661 B16128.132;46782 B16128.114;46454 B16128.147;46512 B16128.115;46663 B16128\
    .133;46784 B16128.116;46885 B16128.143;46973 B16128.117;47049 B16128.134;47111 B16128.118"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14064 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-576663) 33554432, degreeTerms% "14064 1;14069 \
    -1;23120 -1;24055 -1;29584 -2;34289 -2;36107 -1;40268 -1;31593 -1;34522 -1;39698 -2;40760 -2;4\
    4520 -1;44719 -1;38684 -1;45014 -1;41769 -2;45565 -2;43038 -1;46335 -1;45688 -1;45958 -1;4651\
    1 -2;46783 -2;46974 -1;47112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14069 B16128.86;23120 B16128.87;24055 B16128.88;29584 B16128.89;34289 B16128.90;29584 B16\
      128.91;34289 B16128.92;36107 B16128.93;40268 B16128.94;31593 B16128.95;34522 B16128.96;3\
      9698 B16128.97;40760 B16128.98;39698 B16128.99;40760 B16128.100;44520 B16128.101;44719 B\
      16128.102;38684 B16128.103;45014 B16128.104;41769 B16128.105;45565 B16128.106;41769 B161\
      28.107;45565 B16128.108;43038 B16128.109;46335 B16128.110;45688 B16128.111;45958 B16128.\
      112;46511 B16128.113;46783 B16128.114;46511 B16128.115;46783 B16128.116;46974 B16128.117\
      \x3b47112 B16128.118"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14064 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-725975) 33554432, degreeTerms% "14064 1;14068 \
    -1;23375 -1;24055 -1;31854 -2;34289 -2;39857 -1;40268 -1;31933 -1;34522 -1;40101 -2;40760 -2;4\
    4637 -1;44719 -1;43988 -1;45014 -1;45371 -2;45565 -2;46273 -1;46335 -1;45813 -1;45958 -1;4666\
    2 -2;46783 -2;47050 -1;47112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14068 B16128.86;23375 B16128.119;24055 B16128.88;31854 B16128.120;34289 B16128.90;31854 B16128\
    .121;34289 B16128.92;39857 B16128.122;40268 B16128.94;31933 B16128.123;34522 B16128.96;40101 B\
    16128.124;40760 B16128.98;40101 B16128.125;40760 B16128.100;44637 B16128.126;44719 B16128.102;\
    43988 B16128.127;45014 B16128.104;45371 B16128.128;45565 B16128.106;45371 B16128.129;45565 B16\
    128.108;46273 B16128.130;46335 B16128.110;45813 B16128.131;45958 B16128.112;46662 B16128.132;4\
    6783 B16128.114;46662 B16128.133;46783 B16128.116;47050 B16128.134;47112 B16128.118"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14064 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-57127) 4194304, degreeTerms% "14064 1;1406\
    7 -1;26957 -1;29584 -1;31854 -1;34289 -1;33924 -1;36107 -1;39857 -1;40268 -1;38749 -1;3969\
    8 -1;40101 -1;40760 -1;44231 -1;44520 -1;44637 -1;44719 -1;39687 -1;41769 -1;45371 -1;4556\
    5 -1;42445 -1;43038 -1;46273 -1;46335 -1;46453 -1;46511 -1;46662 -1;46783 -1;46886 -1;4697\
    4 -1;47050 -1;47112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14067 B16128.135;26957 B16128.136;29584 B16128.89;31854 B16128.120;34289 B16128.90;33924 \
      B16128.137;36107 B16128.93;39857 B16128.122;40268 B16128.94;38749 B16128.138;39698 B1612\
      8.97;40101 B16128.124;40760 B16128.98;44231 B16128.139;44520 B16128.101;44637 B16128.126\
      \x3b44719 B16128.102;39687 B16128.140;41769 B16128.105;45371 B16128.128;45565 B16128.106\
      \x3b42445 B16128.141;43038 B16128.109;46273 B16128.130;46335 B16128.110;46453 B16128.142\
      \x3b46511 B16128.113;46662 B16128.132;46783 B16128.114;46886 B16128.143;46974 B16128.117\
      \x3b47050 B16128.134;47112 B16128.118"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-57127) 4194304, degreeTerms% "14064 1;1406\
    7 -1;26957 -1;29584 -1;31854 -1;34289 -1;33924 -1;36107 -1;39857 -1;40268 -1;38749 -1;3969\
    8 -1;40101 -1;40760 -1;44231 -1;44520 -1;44637 -1;44719 -1;39687 -1;41769 -1;45371 -1;4556\
    5 -1;42445 -1;43038 -1;46273 -1;46335 -1;46453 -1;46511 -1;46662 -1;46783 -1;46886 -1;4697\
    4 -1;47050 -1;47112 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14064 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-109693) 8388608, degreeTerms% "14064 1;14066 -\
    1;30779 -1;31593 -1;31933 -1;34522 -1;38749 -2;39698 -2;40101 -2;40760 -2;44231 -1;44520 -1;44\
    637 -1;44719 -1;44345 -1;45688 -1;45813 -1;45958 -1;46453 -2;46511 -2;46662 -2;46783 -2;46886 \
    -1;46974 -1;47050 -1;47112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14066 B16128.86;30779 B16128.144;31593 B16128.95;31933 B16128.123;34522 B16128.96;38749 B\
      16128.138;39698 B16128.97;40101 B16128.124;40760 B16128.98;38749 B16128.145;39698 B16128\
      .99;40101 B16128.125;40760 B16128.100;44231 B16128.139;44520 B16128.101;44637 B16128.126\
      \x3b44719 B16128.102;44345 B16128.146;45688 B16128.111;45813 B16128.131;45958 B16128.112\
      \x3b46453 B16128.142;46511 B16128.113;46662 B16128.132;46783 B16128.114;46453 B16128.147\
      \x3b46511 B16128.115;46662 B16128.133;46783 B16128.116;46886 B16128.143;46974 B16128.117\
      \x3b47050 B16128.134;47112 B16128.118"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14064 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-575873) 33554432, degreeTerms% "14064 1;14065 \
    -1;37907 -1;38684 -1;43988 -1;45014 -1;39687 -2;41769 -2;45371 -2;45565 -2;42445 -1;43038 -1;4\
    6273 -1;46335 -1;44345 -1;45688 -1;45813 -1;45958 -1;46453 -2;46511 -2;46662 -2;46783 -2;4688\
    6 -1;46974 -1;47050 -1;47112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14065 B16128.86;37907 B16128.148;38684 B16128.103;43988 B16128.127;45014 B16128.104;39687 B161\
    28.140;41769 B16128.105;45371 B16128.128;45565 B16128.106;39687 B16128.149;41769 B16128.107;45\
    371 B16128.129;45565 B16128.108;42445 B16128.141;43038 B16128.109;46273 B16128.130;46335 B1612\
    8.110;44345 B16128.146;45688 B16128.111;45813 B16128.131;45958 B16128.112;46453 B16128.142;465\
    11 B16128.113;46662 B16128.132;46783 B16128.114;46453 B16128.147;46511 B16128.115;46662 B16128\
    .133;46783 B16128.116;46886 B16128.143;46974 B16128.117;47050 B16128.134;47112 B16128.118"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16288


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14070 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-552133) 67108864, degreeTerms% "14070 1;14075 -\
    1;23121 -1;24056 -1;29585 -2;34291 -2;36106 -1;40269 -1;31596 -1;34525 -1;39701 -2;40762 -2;44\
    521 -1;44720 -1;38663 -1;45012 -1;41756 -2;45566 -2;43030 -1;46336 -1;45690 -1;45960 -1;46513 \
    -2;46785 -2;46975 -1;47113 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14075 B16128.86;23121 B16128.87;24056 B16128.88;29585 B16128.89;34291 B16128.90;29585 B16\
      128.91;34291 B16128.92;36106 B16128.93;40269 B16128.94;31596 B16128.95;34525 B16128.96;3\
      9701 B16128.97;40762 B16128.98;39701 B16128.99;40762 B16128.100;44521 B16128.101;44720 B\
      16128.102;38663 B16128.103;45012 B16128.104;41756 B16128.105;45566 B16128.106;41756 B161\
      28.107;45566 B16128.108;43030 B16128.109;46336 B16128.110;45690 B16128.111;45960 B16128.\
      112;46513 B16128.113;46785 B16128.114;46513 B16128.115;46785 B16128.116;46975 B16128.117\
      \x3b47113 B16128.118"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14070 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-950245) 67108864, degreeTerms% "14070 1;14074 -\
    1;23376 -1;24056 -1;31855 -2;34291 -2;39858 -1;40269 -1;31935 -1;34525 -1;40103 -2;40762 -2;44\
    638 -1;44720 -1;43985 -1;45012 -1;45370 -2;45566 -2;46272 -1;46336 -1;45815 -1;45960 -1;46664 \
    -2;46785 -2;47051 -1;47113 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14074 B16128.86;23376 B16128.119;24056 B16128.88;31855 B16128.120;34291 B16128.90;31855 B16128\
    .121;34291 B16128.92;39858 B16128.122;40269 B16128.94;31935 B16128.123;34525 B16128.96;40103 B\
    16128.124;40762 B16128.98;40103 B16128.125;40762 B16128.100;44638 B16128.126;44720 B16128.102;\
    43985 B16128.127;45012 B16128.104;45370 B16128.128;45566 B16128.106;45370 B16128.129;45566 B16\
    128.108;46272 B16128.130;46336 B16128.110;45815 B16128.131;45960 B16128.112;46664 B16128.132;4\
    6785 B16128.114;46664 B16128.133;46785 B16128.116;47051 B16128.134;47113 B16128.118"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14070 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1045297) 67108864, degreeTerms% "14070 1;14\
    073 -1;26958 -1;29585 -1;31855 -1;34291 -1;33923 -1;36106 -1;39858 -1;40269 -1;38751 -1;39\
    701 -1;40103 -1;40762 -1;44232 -1;44521 -1;44638 -1;44720 -1;39664 -1;41756 -1;45370 -1;45\
    566 -1;42440 -1;43030 -1;46272 -1;46336 -1;46455 -1;46513 -1;46664 -1;46785 -1;46887 -1;46\
    975 -1;47051 -1;47113 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14073 B16128.135;26958 B16128.136;29585 B16128.89;31855 B16128.120;34291 B16128.90;33923 \
      B16128.137;36106 B16128.93;39858 B16128.122;40269 B16128.94;38751 B16128.138;39701 B1612\
      8.97;40103 B16128.124;40762 B16128.98;44232 B16128.139;44521 B16128.101;44638 B16128.126\
      \x3b44720 B16128.102;39664 B16128.140;41756 B16128.105;45370 B16128.128;45566 B16128.106\
      \x3b42440 B16128.141;43030 B16128.109;46272 B16128.130;46336 B16128.110;46455 B16128.142\
      \x3b46513 B16128.113;46664 B16128.132;46785 B16128.114;46887 B16128.143;46975 B16128.117\
      \x3b47051 B16128.134;47113 B16128.118"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1045297) 67108864, degreeTerms% "14070 1;14\
    073 -1;26958 -1;29585 -1;31855 -1;34291 -1;33923 -1;36106 -1;39858 -1;40269 -1;38751 -1;39\
    701 -1;40103 -1;40762 -1;44232 -1;44521 -1;44638 -1;44720 -1;39664 -1;41756 -1;45370 -1;45\
    566 -1;42440 -1;43030 -1;46272 -1;46336 -1;46455 -1;46513 -1;46664 -1;46785 -1;46887 -1;46\
    975 -1;47051 -1;47113 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14070 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-7397) 524288, degreeTerms% "14070 1;14072 -1;30\
    805 -1;31596 -1;31935 -1;34525 -1;38751 -2;39701 -2;40103 -2;40762 -2;44232 -1;44521 -1;44638 \
    -1;44720 -1;44372 -1;45690 -1;45815 -1;45960 -1;46455 -2;46513 -2;46664 -2;46785 -2;46887 -1;4\
    6975 -1;47051 -1;47113 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14072 B16128.86;30805 B16128.144;31596 B16128.95;31935 B16128.123;34525 B16128.96;38751 B\
      16128.138;39701 B16128.97;40103 B16128.124;40762 B16128.98;38751 B16128.145;39701 B16128\
      .99;40103 B16128.125;40762 B16128.100;44232 B16128.139;44521 B16128.101;44638 B16128.126\
      \x3b44720 B16128.102;44372 B16128.146;45690 B16128.111;45815 B16128.131;45960 B16128.112\
      \x3b46455 B16128.142;46513 B16128.113;46664 B16128.132;46785 B16128.114;46455 B16128.147\
      \x3b46513 B16128.115;46664 B16128.133;46785 B16128.116;46887 B16128.143;46975 B16128.117\
      \x3b47051 B16128.134;47113 B16128.118"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14070 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1218581) 67108864, degreeTerms% "14070 1;14071 \
    -1;37877 -1;38663 -1;43985 -1;45012 -1;39664 -2;41756 -2;45370 -2;45566 -2;42440 -1;43030 -1;4\
    6272 -1;46336 -1;44372 -1;45690 -1;45815 -1;45960 -1;46455 -2;46513 -2;46664 -2;46785 -2;4688\
    7 -1;46975 -1;47051 -1;47113 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14071 B16128.86;37877 B16128.148;38663 B16128.103;43985 B16128.127;45012 B16128.104;39664 B161\
    28.140;41756 B16128.105;45370 B16128.128;45566 B16128.106;39664 B16128.149;41756 B16128.107;45\
    370 B16128.129;45566 B16128.108;42440 B16128.141;43030 B16128.109;46272 B16128.130;46336 B1612\
    8.110;44372 B16128.146;45690 B16128.111;45815 B16128.131;45960 B16128.112;46455 B16128.142;465\
    13 B16128.113;46664 B16128.132;46785 B16128.114;46455 B16128.147;46513 B16128.115;46664 B16128\
    .133;46785 B16128.116;46887 B16128.143;46975 B16128.117;47051 B16128.134;47113 B16128.118"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14076 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-353015) 16777216, degreeTerms% "14076 1;14082 -\
    1;23123 -1;24057 -1;29587 -1;34292 -1;29591 -1;34293 -1;36109 -1;40270 -1;31597 -1;34526 -1;39\
    702 -1;40763 -1;39703 -1;40764 -1;44522 -1;44721 -1;38689 -1;45016 -1;41771 -1;45568 -1;41774 \
    -1;45569 -1;43040 -1;46338 -1;45691 -1;45962 -1;46514 -1;46787 -1;46515 -1;46788 -1;46979 -1;4\
    7118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14082 B16128.86;23123 B16128.87;24057 B16128.88;29587 B16128.89;34292 B16128.90;29591 B16\
      128.91;34293 B16128.92;36109 B16128.93;40270 B16128.94;31597 B16128.95;34526 B16128.96;3\
      9702 B16128.97;40763 B16128.98;39703 B16128.99;40764 B16128.100;44522 B16128.101;44721 B\
      16128.102;38689 B16128.103;45016 B16128.104;41771 B16128.105;45568 B16128.106;41774 B161\
      28.107;45569 B16128.108;43040 B16128.109;46338 B16128.110;45691 B16128.111;45962 B16128.\
      112;46514 B16128.113;46787 B16128.114;46515 B16128.115;46788 B16128.116;46979 B16128.117\
      \x3b47118 B16128.118"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14076 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-141237) 8388608, degreeTerms% "14076 1;1408\
    1 -1;23371 -1;24057 -1;31848 -1;34292 -1;31849 -1;34293 -1;39856 -1;40270 -1;31930 -1;3452\
    6 -1;40096 -1;40763 -1;40097 -1;40764 -1;44636 -1;44721 -1;43983 -1;45016 -1;45372 -1;4556\
    8 -1;45375 -1;45569 -1;46275 -1;46338 -1;45817 -1;45962 -1;46666 -1;46787 -1;46667 -1;4678\
    8 -1;47056 -1;47118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14081 B16128.86;23371 B16128.119;24057 B16128.88;31848 B16128.120;34292 B16128.90;31849 B16128\
    .121;34293 B16128.92;39856 B16128.152;40270 B16128.94;31930 B16128.123;34526 B16128.96;40096 B\
    16128.124;40763 B16128.98;40097 B16128.125;40764 B16128.100;44636 B16128.153;44721 B16128.102;\
    43983 B16128.127;45016 B16128.104;45372 B16128.128;45568 B16128.106;45375 B16128.129;45569 B16\
    128.108;46275 B16128.130;46338 B16128.110;45817 B16128.131;45962 B16128.112;46666 B16128.132;4\
    6787 B16128.114;46667 B16128.133;46788 B16128.116;47056 B16128.134;47118 B16128.118"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14076 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1342567) 67108864, degreeTerms% "14076 1;14\
    080 -1;26921 -1;29587 -1;31848 -1;34292 -1;33904 -1;36109 -1;39856 -1;40270 -1;38752 -1;39\
    702 -1;40096 -1;40763 -1;44233 -1;44522 -1;44636 -1;44721 -1;39637 -1;41771 -1;45372 -1;45\
    568 -1;42419 -1;43040 -1;46275 -1;46338 -1;46456 -1;46514 -1;46666 -1;46787 -1;46891 -1;46\
    979 -1;47056 -1;47118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14080 B16128.86;26921 B16128.136;29587 B16128.89;31848 B16128.120;34292 B16128.90;33904 B16128\
    .137;36109 B16128.93;39856 B16128.152;40270 B16128.94;38752 B16128.138;39702 B16128.97;40096 B\
    16128.124;40763 B16128.98;44233 B16128.139;44522 B16128.101;44636 B16128.153;44721 B16128.102;\
    39637 B16128.140;41771 B16128.105;45372 B16128.128;45568 B16128.106;42419 B16128.141;43040 B16\
    128.109;46275 B16128.130;46338 B16128.110;46456 B16128.142;46514 B16128.113;46666 B16128.132;4\
    6787 B16128.114;46891 B16128.143;46979 B16128.117;47056 B16128.134;47118 B16128.118"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14076 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-588759) 33554432, degreeTerms% "14076 1;14079 -\
    1;26959 -1;29591 -1;31849 -1;34293 -1;33904 -1;36109 -1;39856 -1;40270 -1;38753 -1;39703 -1;40\
    097 -1;40764 -1;44233 -1;44522 -1;44636 -1;44721 -1;39688 -1;41774 -1;45375 -1;45569 -1;42419 \
    -1;43040 -1;46275 -1;46338 -1;46457 -1;46515 -1;46667 -1;46788 -1;46891 -1;46979 -1;47056 -1;4\
    7118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14079 B16128.86;26959 B16128.151;29591 B16128.91;31849 B16128.121;34293 B16128.92;33904 B\
      16128.137;36109 B16128.93;39856 B16128.152;40270 B16128.94;38753 B16128.145;39703 B16128\
      .99;40097 B16128.125;40764 B16128.100;44233 B16128.139;44522 B16128.101;44636 B16128.153\
      \x3b44721 B16128.102;39688 B16128.149;41774 B16128.107;45375 B16128.129;45569 B16128.108\
      \x3b42419 B16128.141;43040 B16128.109;46275 B16128.130;46338 B16128.110;46457 B16128.147\
      \x3b46515 B16128.115;46667 B16128.133;46788 B16128.116;46891 B16128.143;46979 B16128.117\
      \x3b47056 B16128.134;47118 B16128.118"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14076 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-625305) 33554432, degreeTerms% "14076 1;14\
    078 -1;30806 -1;31597 -1;31930 -1;34526 -1;38752 -1;39702 -1;40096 -1;40763 -1;38753 -1;39\
    703 -1;40097 -1;40764 -1;44233 -1;44522 -1;44636 -1;44721 -1;44389 -1;45691 -1;45817 -1;45\
    962 -1;46456 -1;46514 -1;46666 -1;46787 -1;46457 -1;46515 -1;46667 -1;46788 -1;46891 -1;46\
    979 -1;47056 -1;47118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14078 B16128.86;30806 B16128.144;31597 B16128.95;31930 B16128.123;34526 B16128.96;38752 B\
      16128.138;39702 B16128.97;40096 B16128.124;40763 B16128.98;38753 B16128.145;39703 B16128\
      .99;40097 B16128.125;40764 B16128.100;44233 B16128.139;44522 B16128.101;44636 B16128.153\
      \x3b44721 B16128.102;44389 B16128.146;45691 B16128.111;45817 B16128.131;45962 B16128.112\
      \x3b46456 B16128.142;46514 B16128.113;46666 B16128.132;46787 B16128.114;46457 B16128.147\
      \x3b46515 B16128.115;46667 B16128.133;46788 B16128.116;46891 B16128.143;46979 B16128.117\
      \x3b47056 B16128.134;47118 B16128.118"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14076 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1110367) 67108864, degreeTerms% "14076 1;1\
    4077 -1;37909 -1;38689 -1;43983 -1;45016 -1;39637 -1;41771 -1;45372 -1;45568 -1;39688 -1;4\
    1774 -1;45375 -1;45569 -1;42419 -1;43040 -1;46275 -1;46338 -1;44389 -1;45691 -1;45817 -1;4\
    5962 -1;46456 -1;46514 -1;46666 -1;46787 -1;46457 -1;46515 -1;46667 -1;46788 -1;46891 -1;4\
    6979 -1;47056 -1;47118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14077 B16128.86;37909 B16128.148;38689 B16128.103;43983 B16128.127;45016 B16128.104;39637 B161\
    28.140;41771 B16128.105;45372 B16128.128;45568 B16128.106;39688 B16128.149;41774 B16128.107;45\
    375 B16128.129;45569 B16128.108;42419 B16128.141;43040 B16128.109;46275 B16128.130;46338 B1612\
    8.110;44389 B16128.146;45691 B16128.111;45817 B16128.131;45962 B16128.112;46456 B16128.142;465\
    14 B16128.113;46666 B16128.132;46787 B16128.114;46457 B16128.147;46515 B16128.115;46667 B16128\
    .133;46788 B16128.116;46891 B16128.143;46979 B16128.117;47056 B16128.134;47118 B16128.118"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14083 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-9085) 1048576, degreeTerms% "14083 1;1408\
    8 -1;23124 -1;24058 -1;29592 -2;34295 -2;36111 -1;40272 -1;31598 -1;34528 -1;39704 -2;4076\
    5 -2;44523 -1;44722 -1;38686 -1;45015 -1;41776 -2;45570 -2;43043 -1;46339 -1;45692 -1;4596\
    3 -1;46516 -2;46789 -2;46980 -1;47119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14088 B16128.86;23124 B16128.87;24058 B16128.88;29592 B16128.89;34295 B16128.90;29592 B16\
      128.91;34295 B16128.92;36111 B16128.93;40272 B16128.94;31598 B16128.95;34528 B16128.96;3\
      9704 B16128.97;40765 B16128.98;39704 B16128.99;40765 B16128.100;44523 B16128.101;44722 B\
      16128.102;38686 B16128.103;45015 B16128.104;41776 B16128.105;45570 B16128.106;41776 B161\
      28.107;45570 B16128.108;43043 B16128.109;46339 B16128.110;45692 B16128.111;45963 B16128.\
      112;46516 B16128.113;46789 B16128.114;46516 B16128.115;46789 B16128.116;46980 B16128.117\
      \x3b47119 B16128.118"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14083 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1213217) 67108864, degreeTerms% "14083 1;1\
    4087 -1;23372 -1;24058 -1;31851 -2;34295 -2;39858 -1;40272 -1;31932 -1;34528 -1;40099 -2;4\
    0765 -2;44638 -1;44722 -1;43973 -1;45015 -1;45378 -2;45570 -2;46279 -1;46339 -1;45818 -1;4\
    5963 -1;46668 -2;46789 -2;47057 -1;47119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14087 B16128.86;23372 B16128.119;24058 B16128.88;31851 B16128.120;34295 B16128.90;31851 B16128\
    .121;34295 B16128.92;39858 B16128.152;40272 B16128.94;31932 B16128.123;34528 B16128.96;40099 B\
    16128.124;40765 B16128.98;40099 B16128.125;40765 B16128.100;44638 B16128.153;44722 B16128.102;\
    43973 B16128.127;45015 B16128.104;45378 B16128.128;45570 B16128.106;45378 B16128.129;45570 B16\
    128.108;46279 B16128.130;46339 B16128.110;45818 B16128.131;45963 B16128.112;46668 B16128.132;4\
    6789 B16128.114;46668 B16128.133;46789 B16128.116;47057 B16128.134;47119 B16128.118"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14083 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-571475) 67108864, degreeTerms% "14083 1;14\
    086 -1;26960 -1;29592 -1;31851 -1;34295 -1;33925 -1;36111 -1;39858 -1;40272 -1;38754 -1;39\
    704 -1;40099 -1;40765 -1;44234 -1;44523 -1;44638 -1;44722 -1;39671 -1;41776 -1;45378 -1;45\
    570 -1;42446 -1;43043 -1;46279 -1;46339 -1;46458 -1;46516 -1;46668 -1;46789 -1;46892 -1;46\
    980 -1;47057 -1;47119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14086 B16128.135;26960 B16128.136;29592 B16128.89;31851 B16128.120;34295 B16128.90;33925 \
      B16128.137;36111 B16128.93;39858 B16128.152;40272 B16128.94;38754 B16128.138;39704 B1612\
      8.97;40099 B16128.124;40765 B16128.98;44234 B16128.139;44523 B16128.101;44638 B16128.153\
      \x3b44722 B16128.102;39671 B16128.140;41776 B16128.105;45378 B16128.128;45570 B16128.106\
      \x3b42446 B16128.141;43043 B16128.109;46279 B16128.130;46339 B16128.110;46458 B16128.142\
      \x3b46516 B16128.113;46668 B16128.132;46789 B16128.114;46892 B16128.143;46980 B16128.117\
      \x3b47057 B16128.134;47119 B16128.118"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-571475) 67108864, degreeTerms% "14083 1;14\
    086 -1;26960 -1;29592 -1;31851 -1;34295 -1;33925 -1;36111 -1;39858 -1;40272 -1;38754 -1;39\
    704 -1;40099 -1;40765 -1;44234 -1;44523 -1;44638 -1;44722 -1;39671 -1;41776 -1;45378 -1;45\
    570 -1;42446 -1;43043 -1;46279 -1;46339 -1;46458 -1;46516 -1;46668 -1;46789 -1;46892 -1;46\
    980 -1;47057 -1;47119 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows16288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16304


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14083 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-857679) 67108864, degreeTerms% "14083 1;14085 -\
    1;30807 -1;31598 -1;31932 -1;34528 -1;38754 -2;39704 -2;40099 -2;40765 -2;44234 -1;44523 -1;44\
    638 -1;44722 -1;44378 -1;45692 -1;45818 -1;45963 -1;46458 -2;46516 -2;46668 -2;46789 -2;46892 \
    -1;46980 -1;47057 -1;47119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14085 B16128.86;30807 B16128.144;31598 B16128.95;31932 B16128.123;34528 B16128.96;38754 B\
      16128.138;39704 B16128.97;40099 B16128.124;40765 B16128.98;38754 B16128.145;39704 B16128\
      .99;40099 B16128.125;40765 B16128.100;44234 B16128.139;44523 B16128.101;44638 B16128.153\
      \x3b44722 B16128.102;44378 B16128.146;45692 B16128.111;45818 B16128.131;45963 B16128.112\
      \x3b46458 B16128.142;46516 B16128.113;46668 B16128.132;46789 B16128.114;46458 B16128.147\
      \x3b46516 B16128.115;46668 B16128.133;46789 B16128.116;46892 B16128.143;46980 B16128.117\
      \x3b47057 B16128.134;47119 B16128.118"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14083 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-196107) 16777216, degreeTerms% "14083 1;14084 -\
    1;37885 -1;38686 -1;43973 -1;45015 -1;39671 -2;41776 -2;45378 -2;45570 -2;42446 -1;43043 -1;46\
    279 -1;46339 -1;44378 -1;45692 -1;45818 -1;45963 -1;46458 -2;46516 -2;46668 -2;46789 -2;46892 \
    -1;46980 -1;47057 -1;47119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14084 B16128.86;37885 B16128.148;38686 B16128.103;43973 B16128.127;45015 B16128.104;39671 B161\
    28.140;41776 B16128.105;45378 B16128.128;45570 B16128.106;39671 B16128.149;41776 B16128.107;45\
    378 B16128.129;45570 B16128.108;42446 B16128.141;43043 B16128.109;46279 B16128.130;46339 B1612\
    8.110;44378 B16128.146;45692 B16128.111;45818 B16128.131;45963 B16128.112;46458 B16128.142;465\
    16 B16128.113;46668 B16128.132;46789 B16128.114;46458 B16128.147;46516 B16128.115;46668 B16128\
    .133;46789 B16128.116;46892 B16128.143;46980 B16128.117;47057 B16128.134;47119 B16128.118"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14089 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-543663) 33554432, degreeTerms% "14089 1;14094 -\
    1;23125 -1;24059 -1;29588 -2;34296 -2;36108 -1;40273 -1;31601 -1;34531 -1;39706 -2;40767 -2;44\
    524 -1;44723 -1;38688 -1;45018 -1;41770 -2;45573 -2;43039 -1;46342 -1;45696 -1;45967 -1;46521 \
    -2;46794 -2;46981 -1;47120 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14094 B16128.86;23125 B16128.87;24059 B16128.88;29588 B16128.89;34296 B16128.90;29588 B16\
      128.91;34296 B16128.92;36108 B16128.93;40273 B16128.94;31601 B16128.95;34531 B16128.96;3\
      9706 B16128.97;40767 B16128.98;39706 B16128.99;40767 B16128.100;44524 B16128.101;44723 B\
      16128.102;38688 B16128.103;45018 B16128.104;41770 B16128.105;45573 B16128.106;41770 B161\
      28.107;45573 B16128.108;43039 B16128.109;46342 B16128.110;45696 B16128.111;45967 B16128.\
      112;46521 B16128.113;46794 B16128.114;46521 B16128.115;46794 B16128.116;46981 B16128.117\
      \x3b47120 B16128.118"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14089 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-581033) 33554432, degreeTerms% "14089 1;14093 -\
    1;23377 -1;24059 -1;31856 -2;34296 -2;39859 -1;40273 -1;31938 -1;34531 -1;40105 -2;40767 -2;44\
    639 -1;44723 -1;43989 -1;45018 -1;45361 -2;45573 -2;46274 -1;46342 -1;45822 -1;45967 -1;46673 \
    -2;46794 -2;47058 -1;47120 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14093 B16128.86;23377 B16128.119;24059 B16128.88;31856 B16128.120;34296 B16128.90;31856 B16128\
    .121;34296 B16128.92;39859 B16128.122;40273 B16128.94;31938 B16128.123;34531 B16128.96;40105 B\
    16128.124;40767 B16128.98;40105 B16128.125;40767 B16128.100;44639 B16128.126;44723 B16128.102;\
    43989 B16128.127;45018 B16128.104;45361 B16128.154;45573 B16128.106;45361 B16128.155;45573 B16\
    128.108;46274 B16128.130;46342 B16128.110;45822 B16128.131;45967 B16128.112;46673 B16128.132;4\
    6794 B16128.114;46673 B16128.133;46794 B16128.116;47058 B16128.134;47120 B16128.118"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14089 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-764949) 67108864, degreeTerms% "14089 1;14092 -\
    1;26931 -1;29588 -1;31856 -1;34296 -1;33882 -1;36108 -1;39859 -1;40273 -1;38756 -1;39706 -1;40\
    105 -1;40767 -1;44235 -1;44524 -1;44639 -1;44723 -1;39626 -1;41770 -1;45361 -1;45573 -1;42395 \
    -1;43039 -1;46274 -1;46342 -1;46463 -1;46521 -1;46673 -1;46794 -1;46893 -1;46981 -1;47058 -1;4\
    7120 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14092 B16128.135;26931 B16128.136;29588 B16128.89;31856 B16128.120;34296 B16128.90;33882 \
      B16128.137;36108 B16128.93;39859 B16128.122;40273 B16128.94;38756 B16128.138;39706 B1612\
      8.97;40105 B16128.124;40767 B16128.98;44235 B16128.139;44524 B16128.101;44639 B16128.126\
      \x3b44723 B16128.102;39626 B16128.140;41770 B16128.105;45361 B16128.154;45573 B16128.106\
      \x3b42395 B16128.141;43039 B16128.109;46274 B16128.130;46342 B16128.110;46463 B16128.142\
      \x3b46521 B16128.113;46673 B16128.132;46794 B16128.114;46893 B16128.143;46981 B16128.117\
      \x3b47058 B16128.134;47120 B16128.118"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-764949) 67108864, degreeTerms% "14089 1;14092 -\
    1;26931 -1;29588 -1;31856 -1;34296 -1;33882 -1;36108 -1;39859 -1;40273 -1;38756 -1;39706 -1;40\
    105 -1;40767 -1;44235 -1;44524 -1;44639 -1;44723 -1;39626 -1;41770 -1;45361 -1;45573 -1;42395 \
    -1;43039 -1;46274 -1;46342 -1;46463 -1;46521 -1;46673 -1;46794 -1;46893 -1;46981 -1;47058 -1;4\
    7120 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14089 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-513109) 33554432, degreeTerms% "14089 1;14091 -\
    1;30808 -1;31601 -1;31938 -1;34531 -1;38756 -2;39706 -2;40105 -2;40767 -2;44235 -1;44524 -1;44\
    639 -1;44723 -1;44390 -1;45696 -1;45822 -1;45967 -1;46463 -2;46521 -2;46673 -2;46794 -2;46893 \
    -1;46981 -1;47058 -1;47120 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14091 B16128.86;30808 B16128.144;31601 B16128.95;31938 B16128.123;34531 B16128.96;38756 B\
      16128.138;39706 B16128.97;40105 B16128.124;40767 B16128.98;38756 B16128.145;39706 B16128\
      .99;40105 B16128.125;40767 B16128.100;44235 B16128.139;44524 B16128.101;44639 B16128.126\
      \x3b44723 B16128.102;44390 B16128.146;45696 B16128.111;45822 B16128.131;45967 B16128.112\
      \x3b46463 B16128.142;46521 B16128.113;46673 B16128.132;46794 B16128.114;46463 B16128.147\
      \x3b46521 B16128.115;46673 B16128.133;46794 B16128.116;46893 B16128.143;46981 B16128.117\
      \x3b47058 B16128.134;47120 B16128.118"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14089 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1130793) 67108864, degreeTerms% "14089 1;14090 \
    -1;37908 -1;38688 -1;43989 -1;45018 -1;39626 -2;41770 -2;45361 -2;45573 -2;42395 -1;43039 -1;4\
    6274 -1;46342 -1;44390 -1;45696 -1;45822 -1;45967 -1;46463 -2;46521 -2;46673 -2;46794 -2;4689\
    3 -1;46981 -1;47058 -1;47120 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14090 B16128.86;37908 B16128.148;38688 B16128.103;43989 B16128.127;45018 B16128.104;39626 B161\
    28.140;41770 B16128.105;45361 B16128.154;45573 B16128.106;39626 B16128.149;41770 B16128.107;45\
    361 B16128.155;45573 B16128.108;42395 B16128.141;43039 B16128.109;46274 B16128.130;46342 B1612\
    8.110;44390 B16128.146;45696 B16128.111;45822 B16128.131;45967 B16128.112;46463 B16128.142;465\
    21 B16128.113;46673 B16128.132;46794 B16128.114;46463 B16128.147;46521 B16128.115;46673 B16128\
    .133;46794 B16128.116;46893 B16128.143;46981 B16128.117;47058 B16128.134;47120 B16128.118"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14095 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-607029) 33554432, degreeTerms% "14095 1;14101 -\
    1;23126 -1;24060 -1;29589 -1;34297 -1;29593 -1;34299 -1;36110 -1;40275 -1;31599 -1;34529 -1;39\
    705 -1;40766 -1;39708 -1;40768 -1;44525 -1;44724 -1;38690 -1;45019 -1;41773 -1;45574 -1;41775 \
    -1;45575 -1;43042 -1;46343 -1;45695 -1;45966 -1;46520 -1;46793 -1;46522 -1;46795 -1;46982 -1;4\
    7121 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14101 B16128.86;23126 B16128.87;24060 B16128.88;29589 B16128.89;34297 B16128.90;29593 B16\
      128.91;34299 B16128.92;36110 B16128.93;40275 B16128.94;31599 B16128.95;34529 B16128.96;3\
      9705 B16128.97;40766 B16128.98;39708 B16128.99;40768 B16128.100;44525 B16128.101;44724 B\
      16128.102;38690 B16128.103;45019 B16128.104;41773 B16128.105;45574 B16128.106;41775 B161\
      28.107;45575 B16128.108;43042 B16128.109;46343 B16128.110;45695 B16128.111;45966 B16128.\
      112;46520 B16128.113;46793 B16128.114;46522 B16128.115;46795 B16128.116;46982 B16128.117\
      \x3b47121 B16128.118"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14095 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1321339) 67108864, degreeTerms% "14095 1;14\
    100 -1;23378 -1;24060 -1;31857 -1;34297 -1;31859 -1;34299 -1;39860 -1;40275 -1;31936 -1;34\
    529 -1;40104 -1;40766 -1;40107 -1;40768 -1;44640 -1;44724 -1;43990 -1;45019 -1;45374 -1;45\
    574 -1;45376 -1;45575 -1;46277 -1;46343 -1;45821 -1;45966 -1;46672 -1;46793 -1;46674 -1;46\
    795 -1;47059 -1;47121 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14100 B16128.86;23378 B16128.119;24060 B16128.88;31857 B16128.120;34297 B16128.90;31859 B16128\
    .121;34299 B16128.92;39860 B16128.152;40275 B16128.94;31936 B16128.123;34529 B16128.96;40104 B\
    16128.124;40766 B16128.98;40107 B16128.125;40768 B16128.100;44640 B16128.153;44724 B16128.102;\
    43990 B16128.127;45019 B16128.104;45374 B16128.128;45574 B16128.106;45376 B16128.129;45575 B16\
    128.108;46277 B16128.130;46343 B16128.110;45821 B16128.131;45966 B16128.112;46672 B16128.132;4\
    6793 B16128.114;46674 B16128.133;46795 B16128.116;47059 B16128.134;47121 B16128.118"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14095 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-739629) 67108864, degreeTerms% "14095 1;14\
    099 -1;26940 -1;29589 -1;31857 -1;34297 -1;33912 -1;36110 -1;39860 -1;40275 -1;38755 -1;39\
    705 -1;40104 -1;40766 -1;44236 -1;44525 -1;44640 -1;44724 -1;39647 -1;41773 -1;45374 -1;45\
    574 -1;42435 -1;43042 -1;46277 -1;46343 -1;46462 -1;46520 -1;46672 -1;46793 -1;46894 -1;46\
    982 -1;47059 -1;47121 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14099 B16128.86;26940 B16128.136;29589 B16128.89;31857 B16128.120;34297 B16128.90;33912 B16128\
    .137;36110 B16128.93;39860 B16128.152;40275 B16128.94;38755 B16128.138;39705 B16128.97;40104 B\
    16128.124;40766 B16128.98;44236 B16128.139;44525 B16128.101;44640 B16128.153;44724 B16128.102;\
    39647 B16128.140;41773 B16128.105;45374 B16128.128;45574 B16128.106;42435 B16128.141;43042 B16\
    128.109;46277 B16128.130;46343 B16128.110;46462 B16128.142;46520 B16128.113;46672 B16128.132;4\
    6793 B16128.114;46894 B16128.143;46982 B16128.117;47059 B16128.134;47121 B16128.118"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14095 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-953997) 67108864, degreeTerms% "14095 1;14\
    098 -1;26961 -1;29593 -1;31859 -1;34299 -1;33912 -1;36110 -1;39860 -1;40275 -1;38758 -1;39\
    708 -1;40107 -1;40768 -1;44236 -1;44525 -1;44640 -1;44724 -1;39689 -1;41775 -1;45376 -1;45\
    575 -1;42435 -1;43042 -1;46277 -1;46343 -1;46464 -1;46522 -1;46674 -1;46795 -1;46894 -1;46\
    982 -1;47059 -1;47121 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14098 B16128.86;26961 B16128.151;29593 B16128.91;31859 B16128.121;34299 B16128.92;33912 B\
      16128.137;36110 B16128.93;39860 B16128.152;40275 B16128.94;38758 B16128.145;39708 B16128\
      .99;40107 B16128.125;40768 B16128.100;44236 B16128.139;44525 B16128.101;44640 B16128.153\
      \x3b44724 B16128.102;39689 B16128.149;41775 B16128.107;45376 B16128.129;45575 B16128.108\
      \x3b42435 B16128.141;43042 B16128.109;46277 B16128.130;46343 B16128.110;46464 B16128.147\
      \x3b46522 B16128.115;46674 B16128.133;46795 B16128.116;46894 B16128.143;46982 B16128.117\
      \x3b47059 B16128.134;47121 B16128.118"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14095 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1025543) 67108864, degreeTerms% "14095 1;1\
    4097 -1;30788 -1;31599 -1;31936 -1;34529 -1;38755 -1;39705 -1;40104 -1;40766 -1;38758 -1;3\
    9708 -1;40107 -1;40768 -1;44236 -1;44525 -1;44640 -1;44724 -1;44355 -1;45695 -1;45821 -1;4\
    5966 -1;46462 -1;46520 -1;46672 -1;46793 -1;46464 -1;46522 -1;46674 -1;46795 -1;46894 -1;4\
    6982 -1;47059 -1;47121 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14097 B16128.86;30788 B16128.144;31599 B16128.95;31936 B16128.123;34529 B16128.96;38755 B\
      16128.138;39705 B16128.97;40104 B16128.124;40766 B16128.98;38758 B16128.145;39708 B16128\
      .99;40107 B16128.125;40768 B16128.100;44236 B16128.139;44525 B16128.101;44640 B16128.153\
      \x3b44724 B16128.102;44355 B16128.146;45695 B16128.111;45821 B16128.131;45966 B16128.112\
      \x3b46462 B16128.142;46520 B16128.113;46672 B16128.132;46793 B16128.114;46464 B16128.147\
      \x3b46522 B16128.115;46674 B16128.133;46795 B16128.116;46894 B16128.143;46982 B16128.117\
      \x3b47059 B16128.134;47121 B16128.118"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14095 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-208671) 16777216, degreeTerms% "14095 1;14\
    096 -1;37910 -1;38690 -1;43990 -1;45019 -1;39647 -1;41773 -1;45374 -1;45574 -1;39689 -1;41\
    775 -1;45376 -1;45575 -1;42435 -1;43042 -1;46277 -1;46343 -1;44355 -1;45695 -1;45821 -1;45\
    966 -1;46462 -1;46520 -1;46672 -1;46793 -1;46464 -1;46522 -1;46674 -1;46795 -1;46894 -1;46\
    982 -1;47059 -1;47121 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14096 B16128.86;37910 B16128.148;38690 B16128.103;43990 B16128.127;45019 B16128.104;39647 B161\
    28.140;41773 B16128.105;45374 B16128.128;45574 B16128.106;39689 B16128.149;41775 B16128.107;45\
    376 B16128.129;45575 B16128.108;42435 B16128.141;43042 B16128.109;46277 B16128.130;46343 B1612\
    8.110;44355 B16128.146;45695 B16128.111;45821 B16128.131;45966 B16128.112;46462 B16128.142;465\
    20 B16128.113;46672 B16128.132;46793 B16128.114;46464 B16128.147;46522 B16128.115;46674 B16128\
    .133;46795 B16128.116;46894 B16128.143;46982 B16128.117;47059 B16128.134;47121 B16128.118"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14102 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-419409) 16777216, degreeTerms% "14102 1;14\
    108 -1;23127 -1;24061 -1;29569 -1;34300 -1;29594 -1;34313 -1;36094 -1;40276 -1;31602 -1;34\
    542 -1;39710 -1;40769 -1;39735 -1;40788 -1;44527 -1;44725 -1;38671 -1;45030 -1;41728 -1;45\
    561 -1;41742 -1;45576 -1;43018 -1;46332 -1;45706 -1;45989 -1;46523 -1;46796 -1;46531 -1;46\
    805 -1;46983 -1;47122 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14108 B16128.86;23127 B16128.87;24061 B16128.88;29569 B16128.89;34300 B16128.90;29594 B16\
      128.91;34313 B16128.92;36094 B16128.93;40276 B16128.94;31602 B16128.95;34542 B16128.96;3\
      9710 B16128.97;40769 B16128.98;39735 B16128.99;40788 B16128.100;44527 B16128.101;44725 B\
      16128.102;38671 B16128.103;45030 B16128.104;41728 B16128.105;45561 B16128.156;41742 B161\
      28.107;45576 B16128.157;43018 B16128.109;46332 B16128.150;45706 B16128.111;45989 B16128.\
      112;46523 B16128.113;46796 B16128.114;46531 B16128.158;46805 B16128.159;46983 B16128.117\
      \x3b47122 B16128.118"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14102 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1263291) 67108864, degreeTerms% "14102 1;1\
    4107 -1;23403 -1;24061 -1;31877 -1;34300 -1;31882 -1;34313 -1;39861 -1;40276 -1;31972 -1;3\
    4542 -1;40155 -1;40769 -1;40172 -1;40788 -1;44642 -1;44725 -1;44020 -1;45030 -1;45347 -1;4\
    5561 -1;45356 -1;45576 -1;46256 -1;46332 -1;45833 -1;45989 -1;46675 -1;46796 -1;46702 -1;4\
    6805 -1;47060 -1;47122 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14107 B16128.86;23403 B16128.119;24061 B16128.88;31877 B16128.120;34300 B16128.90;31882 B16128\
    .121;34313 B16128.92;39861 B16128.122;40276 B16128.94;31972 B16128.123;34542 B16128.96;40155 B\
    16128.124;40769 B16128.98;40172 B16128.125;40788 B16128.100;44642 B16128.126;44725 B16128.102;\
    44020 B16128.127;45030 B16128.104;45347 B16128.128;45561 B16128.156;45356 B16128.129;45576 B16\
    128.157;46256 B16128.130;46332 B16128.150;45833 B16128.131;45989 B16128.112;46675 B16128.132;4\
    6796 B16128.114;46702 B16128.133;46805 B16128.159;47060 B16128.134;47122 B16128.118"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16304
end
end

/- ENReplay.Batches.Degree.B0255 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16320


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14102 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-641519) 33554432, degreeTerms% "14102 1;14106 -\
    1;26905 -1;29569 -1;31877 -1;34300 -1;33886 -1;36094 -1;39861 -1;40276 -1;38760 -1;39710 -1;40\
    155 -1;40769 -1;44239 -1;44527 -1;44642 -1;44725 -1;39605 -1;41728 -1;45347 -1;45561 -1;42399 \
    -1;43018 -1;46256 -1;46332 -1;46465 -1;46523 -1;46675 -1;46796 -1;46895 -1;46983 -1;47060 -1;4\
    7122 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14106 B16320.0;26905 B16320.1;29569 B16320.2;31877 B16320.3;34300 B16320.4;33886 B16320.5;3609\
    4 B16320.6;39861 B16320.7;40276 B16320.8;38760 B16320.9;39710 B16320.10;40155 B16320.11;40769 \
    B16320.12;44239 B16320.13;44527 B16320.14;44642 B16320.15;44725 B16320.16;39605 B16320.17;4172\
    8 B16320.18;45347 B16320.19;45561 B16320.20;42399 B16320.21;43018 B16320.22;46256 B16320.23;46\
    332 B16320.24;46465 B16320.25;46523 B16320.26;46675 B16320.27;46796 B16320.28;46895 B16320.29;\
    46983 B16320.30;47060 B16320.31;47122 B16320.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14102 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-372395) 16777216, degreeTerms% "14102 1;14105 -\
    1;26962 -1;29594 -1;31882 -1;34313 -1;33886 -1;36094 -1;39861 -1;40276 -1;38776 -1;39735 -1;40\
    172 -1;40788 -1;44239 -1;44527 -1;44642 -1;44725 -1;39681 -1;41742 -1;45356 -1;45576 -1;42399 \
    -1;43018 -1;46256 -1;46332 -1;46483 -1;46531 -1;46702 -1;46805 -1;46895 -1;46983 -1;47060 -1;4\
    7122 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14105 B16320.0;26962 B16320.33;29594 B16320.34;31882 B16320.35;34313 B16320.36;33886 B163\
      20.5;36094 B16320.6;39861 B16320.7;40276 B16320.8;38776 B16320.37;39735 B16320.38;40172 \
      B16320.39;40788 B16320.40;44239 B16320.13;44527 B16320.14;44642 B16320.15;44725 B16320.1\
      6;39681 B16320.41;41742 B16320.42;45356 B16320.43;45576 B16320.44;42399 B16320.21;43018 \
      B16320.22;46256 B16320.23;46332 B16320.24;46483 B16320.45;46531 B16320.46;46702 B16320.4\
      7;46805 B16320.48;46895 B16320.29;46983 B16320.30;47060 B16320.31;47122 B16320.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14102 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1410855) 67108864, degreeTerms% "14102 1;14\
    104 -1;30809 -1;31602 -1;31972 -1;34542 -1;38760 -1;39710 -1;40155 -1;40769 -1;38776 -1;39\
    735 -1;40172 -1;40788 -1;44239 -1;44527 -1;44642 -1;44725 -1;44391 -1;45706 -1;45833 -1;45\
    989 -1;46465 -1;46523 -1;46675 -1;46796 -1;46483 -1;46531 -1;46702 -1;46805 -1;46895 -1;46\
    983 -1;47060 -1;47122 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14104 B16320.0;30809 B16320.49;31602 B16320.50;31972 B16320.51;34542 B16320.52;38760 B16320.9;\
    39710 B16320.10;40155 B16320.11;40769 B16320.12;38776 B16320.37;39735 B16320.38;40172 B16320.3\
    9;40788 B16320.40;44239 B16320.13;44527 B16320.14;44642 B16320.15;44725 B16320.16;44391 B16320\
    .53;45706 B16320.54;45833 B16320.55;45989 B16320.56;46465 B16320.25;46523 B16320.26;46675 B163\
    20.27;46796 B16320.28;46483 B16320.45;46531 B16320.46;46702 B16320.47;46805 B16320.48;46895 B1\
    6320.29;46983 B16320.30;47060 B16320.31;47122 B16320.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14102 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-369607) 16777216, degreeTerms% "14102 1;14103 -\
    1;37897 -1;38671 -1;44020 -1;45030 -1;39605 -1;41728 -1;45347 -1;45561 -1;39681 -1;41742 -1;45\
    356 -1;45576 -1;42399 -1;43018 -1;46256 -1;46332 -1;44391 -1;45706 -1;45833 -1;45989 -1;46465 \
    -1;46523 -1;46675 -1;46796 -1;46483 -1;46531 -1;46702 -1;46805 -1;46895 -1;46983 -1;47060 -1;4\
    7122 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14103 B16320.0;37897 B16320.57;38671 B16320.58;44020 B16320.59;45030 B16320.60;39605 B163\
      20.17;41728 B16320.18;45347 B16320.19;45561 B16320.20;39681 B16320.41;41742 B16320.42;45\
      356 B16320.43;45576 B16320.44;42399 B16320.21;43018 B16320.22;46256 B16320.23;46332 B163\
      20.24;44391 B16320.53;45706 B16320.54;45833 B16320.55;45989 B16320.56;46465 B16320.25;46\
      523 B16320.26;46675 B16320.27;46796 B16320.28;46483 B16320.45;46531 B16320.46;46702 B163\
      20.47;46805 B16320.48;46895 B16320.29;46983 B16320.30;47060 B16320.31;47122 B16320.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14109 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1725559) 67108864, degreeTerms% "14109 1;14114 \
    -1;23128 -1;24062 -1;29571 -2;34301 -2;36095 -1;40277 -1;31603 -1;34543 -1;39712 -2;40771 -2;4\
    4528 -1;44726 -1;38672 -1;45031 -1;41729 -2;45562 -2;43019 -1;46333 -1;45707 -1;45990 -1;4652\
    4 -2;46797 -2;46984 -1;47123 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14114 B16320.0;23128 B16320.61;24062 B16320.62;29571 B16320.2;34301 B16320.4;29571 B16320\
      .34;34301 B16320.36;36095 B16320.6;40277 B16320.8;31603 B16320.50;34543 B16320.52;39712 \
      B16320.10;40771 B16320.12;39712 B16320.38;40771 B16320.40;44528 B16320.14;44726 B16320.1\
      6;38672 B16320.58;45031 B16320.60;41729 B16320.18;45562 B16320.20;41729 B16320.42;45562 \
      B16320.44;43019 B16320.22;46333 B16320.24;45707 B16320.54;45990 B16320.56;46524 B16320.6\
      3;46797 B16320.64;46524 B16320.46;46797 B16320.48;46984 B16320.30;47123 B16320.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14109 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1025367) 67108864, degreeTerms% "14109 1;14113 \
    -1;23404 -1;24062 -1;31878 -2;34301 -2;39862 -1;40277 -1;31973 -1;34543 -1;40157 -2;40771 -2;4\
    4643 -1;44726 -1;44021 -1;45031 -1;45348 -2;45562 -2;46257 -1;46333 -1;45834 -1;45990 -1;4667\
    7 -2;46797 -2;47061 -1;47123 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14113 B16320.0;23404 B16320.65;24062 B16320.62;31878 B16320.3;34301 B16320.4;31878 B16320\
      .35;34301 B16320.36;39862 B16320.7;40277 B16320.8;31973 B16320.51;34543 B16320.52;40157 \
      B16320.11;40771 B16320.12;40157 B16320.39;40771 B16320.40;44643 B16320.15;44726 B16320.1\
      6;44021 B16320.59;45031 B16320.60;45348 B16320.19;45562 B16320.20;45348 B16320.43;45562 \
      B16320.44;46257 B16320.23;46333 B16320.24;45834 B16320.55;45990 B16320.56;46677 B16320.2\
      7;46797 B16320.64;46677 B16320.47;46797 B16320.48;47061 B16320.31;47123 B16320.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14109 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-318613) 16777216, degreeTerms% "14109 1;14112 -\
    1;26911 -1;29571 -1;31878 -1;34301 -1;33890 -1;36095 -1;39862 -1;40277 -1;38762 -1;39712 -1;40\
    157 -1;40771 -1;44240 -1;44528 -1;44643 -1;44726 -1;39613 -1;41729 -1;45348 -1;45562 -1;42403 \
    -1;43019 -1;46257 -1;46333 -1;46467 -1;46524 -1;46677 -1;46797 -1;46896 -1;46984 -1;47061 -1;4\
    7123 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14112 B16320.66;26911 B16320.1;29571 B16320.2;31878 B16320.3;34301 B16320.4;33890 B16320.5;360\
    95 B16320.6;39862 B16320.7;40277 B16320.8;38762 B16320.9;39712 B16320.10;40157 B16320.11;4077\
    1 B16320.12;44240 B16320.13;44528 B16320.14;44643 B16320.15;44726 B16320.16;39613 B16320.17;41\
    729 B16320.18;45348 B16320.19;45562 B16320.20;42403 B16320.21;43019 B16320.22;46257 B16320.23;\
    46333 B16320.24;46467 B16320.25;46524 B16320.63;46677 B16320.27;46797 B16320.64;46896 B16320.2\
    9;46984 B16320.30;47061 B16320.31;47123 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-318613) 16777216, degreeTerms% "14109 1;14112 -\
    1;26911 -1;29571 -1;31878 -1;34301 -1;33890 -1;36095 -1;39862 -1;40277 -1;38762 -1;39712 -1;40\
    157 -1;40771 -1;44240 -1;44528 -1;44643 -1;44726 -1;39613 -1;41729 -1;45348 -1;45562 -1;42403 \
    -1;43019 -1;46257 -1;46333 -1;46467 -1;46524 -1;46677 -1;46797 -1;46896 -1;46984 -1;47061 -1;4\
    7123 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14109 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1931407) 67108864, degreeTerms% "14109 1;14111 \
    -1;30810 -1;31603 -1;31973 -1;34543 -1;38762 -2;39712 -2;40157 -2;40771 -2;44240 -1;44528 -1;4\
    4643 -1;44726 -1;44392 -1;45707 -1;45834 -1;45990 -1;46467 -2;46524 -2;46677 -2;46797 -2;4689\
    6 -1;46984 -1;47061 -1;47123 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14111 B16320.0;30810 B16320.49;31603 B16320.50;31973 B16320.51;34543 B16320.52;38762 B16320.9;\
    39712 B16320.10;40157 B16320.11;40771 B16320.12;38762 B16320.37;39712 B16320.38;40157 B16320.3\
    9;40771 B16320.40;44240 B16320.13;44528 B16320.14;44643 B16320.15;44726 B16320.16;44392 B16320\
    .53;45707 B16320.54;45834 B16320.55;45990 B16320.56;46467 B16320.25;46524 B16320.63;46677 B163\
    20.27;46797 B16320.64;46467 B16320.45;46524 B16320.46;46677 B16320.47;46797 B16320.48;46896 B1\
    6320.29;46984 B16320.30;47061 B16320.31;47123 B16320.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14109 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1121439) 67108864, degreeTerms% "14109 1;14110 \
    -1;37898 -1;38672 -1;44021 -1;45031 -1;39613 -2;41729 -2;45348 -2;45562 -2;42403 -1;43019 -1;4\
    6257 -1;46333 -1;44392 -1;45707 -1;45834 -1;45990 -1;46467 -2;46524 -2;46677 -2;46797 -2;4689\
    6 -1;46984 -1;47061 -1;47123 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14110 B16320.0;37898 B16320.57;38672 B16320.58;44021 B16320.59;45031 B16320.60;39613 B163\
      20.17;41729 B16320.18;45348 B16320.19;45562 B16320.20;39613 B16320.41;41729 B16320.42;45\
      348 B16320.43;45562 B16320.44;42403 B16320.21;43019 B16320.22;46257 B16320.23;46333 B163\
      20.24;44392 B16320.53;45707 B16320.54;45834 B16320.55;45990 B16320.56;46467 B16320.25;46\
      524 B16320.63;46677 B16320.27;46797 B16320.64;46467 B16320.45;46524 B16320.46;46677 B163\
      20.47;46797 B16320.48;46896 B16320.29;46984 B16320.30;47061 B16320.31;47123 B16320.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14115 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1001469) 67108864, degreeTerms% "14115 1;1\
    4121 -1;23129 -1;24063 -1;29572 -1;34302 -1;29595 -1;34314 -1;36098 -1;40279 -1;31594 -1;3\
    4533 -1;39711 -1;40770 -1;39724 -1;40780 -1;44529 -1;44727 -1;38674 -1;45032 -1;41733 -1;4\
    5566 -1;41746 -1;45579 -1;43022 -1;46336 -1;45689 -1;45980 -1;46524 -1;46797 -1;46532 -1;4\
    6806 -1;46985 -1;47124 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14121 B16320.0;23129 B16320.61;24063 B16320.62;29572 B16320.2;34302 B16320.4;29595 B16320\
      .34;34314 B16320.36;36098 B16320.6;40279 B16320.8;31594 B16320.67;34533 B16320.52;39711 \
      B16320.10;40770 B16320.12;39724 B16320.38;40780 B16320.40;44529 B16320.14;44727 B16320.1\
      6;38674 B16320.58;45032 B16320.60;41733 B16320.18;45566 B16320.20;41746 B16320.42;45579 \
      B16320.44;43022 B16320.22;46336 B16320.24;45689 B16320.68;45980 B16320.56;46524 B16320.2\
      6;46797 B16320.28;46532 B16320.69;46806 B16320.70;46985 B16320.30;47124 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14115 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1314013) 67108864, degreeTerms% "14115 1;1\
    4120 -1;23405 -1;24063 -1;31879 -1;34302 -1;31883 -1;34314 -1;39863 -1;40279 -1;31967 -1;3\
    4533 -1;40156 -1;40770 -1;40165 -1;40780 -1;44644 -1;44727 -1;44022 -1;45032 -1;45351 -1;4\
    5566 -1;45359 -1;45579 -1;46260 -1;46336 -1;45824 -1;45980 -1;46676 -1;46797 -1;46690 -1;4\
    6806 -1;47062 -1;47124 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14120 B16320.0;23405 B16320.65;24063 B16320.62;31879 B16320.3;34302 B16320.4;31883 B16320\
      .35;34314 B16320.36;39863 B16320.7;40279 B16320.8;31967 B16320.51;34533 B16320.52;40156 \
      B16320.11;40770 B16320.12;40165 B16320.39;40780 B16320.40;44644 B16320.15;44727 B16320.1\
      6;44022 B16320.59;45032 B16320.60;45351 B16320.19;45566 B16320.20;45359 B16320.43;45579 \
      B16320.44;46260 B16320.23;46336 B16320.24;45824 B16320.55;45980 B16320.56;46676 B16320.2\
      7;46797 B16320.28;46690 B16320.47;46806 B16320.70;47062 B16320.31;47124 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14115 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1846297) 67108864, degreeTerms% "14115 1;1\
    4119 -1;26912 -1;29572 -1;31879 -1;34302 -1;33896 -1;36098 -1;39863 -1;40279 -1;38761 -1;3\
    9711 -1;40156 -1;40770 -1;44241 -1;44529 -1;44644 -1;44727 -1;39615 -1;41733 -1;45351 -1;4\
    5566 -1;42409 -1;43022 -1;46260 -1;46336 -1;46466 -1;46524 -1;46676 -1;46797 -1;46897 -1;4\
    6985 -1;47062 -1;47124 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14119 B16320.0;26912 B16320.1;29572 B16320.2;31879 B16320.3;34302 B16320.4;33896 B16320.5;3609\
    8 B16320.6;39863 B16320.7;40279 B16320.8;38761 B16320.9;39711 B16320.10;40156 B16320.11;40770 \
    B16320.12;44241 B16320.13;44529 B16320.14;44644 B16320.15;44727 B16320.16;39615 B16320.17;4173\
    3 B16320.18;45351 B16320.19;45566 B16320.20;42409 B16320.21;43022 B16320.22;46260 B16320.23;46\
    336 B16320.24;46466 B16320.25;46524 B16320.26;46676 B16320.27;46797 B16320.28;46897 B16320.29;\
    46985 B16320.30;47062 B16320.31;47124 B16320.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14115 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1354955) 67108864, degreeTerms% "14115 1;1\
    4118 -1;26963 -1;29595 -1;31883 -1;34314 -1;33896 -1;36098 -1;39863 -1;40279 -1;38767 -1;3\
    9724 -1;40165 -1;40780 -1;44241 -1;44529 -1;44644 -1;44727 -1;39683 -1;41746 -1;45359 -1;4\
    5579 -1;42409 -1;43022 -1;46260 -1;46336 -1;46473 -1;46532 -1;46690 -1;46806 -1;46897 -1;4\
    6985 -1;47062 -1;47124 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14118 B16320.0;26963 B16320.33;29595 B16320.34;31883 B16320.35;34314 B16320.36;33896 B163\
      20.5;36098 B16320.6;39863 B16320.7;40279 B16320.8;38767 B16320.37;39724 B16320.38;40165 \
      B16320.39;40780 B16320.40;44241 B16320.13;44529 B16320.14;44644 B16320.15;44727 B16320.1\
      6;39683 B16320.41;41746 B16320.42;45359 B16320.43;45579 B16320.44;42409 B16320.21;43022 \
      B16320.22;46260 B16320.23;46336 B16320.24;46473 B16320.45;46532 B16320.69;46690 B16320.4\
      7;46806 B16320.70;46897 B16320.29;46985 B16320.30;47062 B16320.31;47124 B16320.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14115 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1662605) 67108864, degreeTerms% "14115 1;1\
    4117 -1;30780 -1;31594 -1;31967 -1;34533 -1;38761 -1;39711 -1;40156 -1;40770 -1;38767 -1;3\
    9724 -1;40165 -1;40780 -1;44241 -1;44529 -1;44644 -1;44727 -1;44346 -1;45689 -1;45824 -1;4\
    5980 -1;46466 -1;46524 -1;46676 -1;46797 -1;46473 -1;46532 -1;46690 -1;46806 -1;46897 -1;4\
    6985 -1;47062 -1;47124 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14117 B16320.0;30780 B16320.49;31594 B16320.67;31967 B16320.51;34533 B16320.52;38761 B16320.9;\
    39711 B16320.10;40156 B16320.11;40770 B16320.12;38767 B16320.37;39724 B16320.38;40165 B16320.3\
    9;40780 B16320.40;44241 B16320.13;44529 B16320.14;44644 B16320.15;44727 B16320.16;44346 B16320\
    .53;45689 B16320.68;45824 B16320.55;45980 B16320.56;46466 B16320.25;46524 B16320.26;46676 B163\
    20.27;46797 B16320.28;46473 B16320.45;46532 B16320.69;46690 B16320.47;46806 B16320.70;46897 B1\
    6320.29;46985 B16320.30;47062 B16320.31;47124 B16320.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14115 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-112155) 8388608, degreeTerms% "14115 1;14116 -\
    1;37900 -1;38674 -1;44022 -1;45032 -1;39615 -1;41733 -1;45351 -1;45566 -1;39683 -1;41746 -1;45\
    359 -1;45579 -1;42409 -1;43022 -1;46260 -1;46336 -1;44346 -1;45689 -1;45824 -1;45980 -1;46466 \
    -1;46524 -1;46676 -1;46797 -1;46473 -1;46532 -1;46690 -1;46806 -1;46897 -1;46985 -1;47062 -1;4\
    7124 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14116 B16320.0;37900 B16320.57;38674 B16320.58;44022 B16320.59;45032 B16320.60;39615 B163\
      20.17;41733 B16320.18;45351 B16320.19;45566 B16320.20;39683 B16320.41;41746 B16320.42;45\
      359 B16320.43;45579 B16320.44;42409 B16320.21;43022 B16320.22;46260 B16320.23;46336 B163\
      20.24;44346 B16320.53;45689 B16320.68;45824 B16320.55;45980 B16320.56;46466 B16320.25;46\
      524 B16320.26;46676 B16320.27;46797 B16320.28;46473 B16320.45;46532 B16320.69;46690 B163\
      20.47;46806 B16320.70;46897 B16320.29;46985 B16320.30;47062 B16320.31;47124 B16320.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16336


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14122 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-120337) 8388608, degreeTerms% "14122 1;1412\
    8 -1;23130 -1;24064 -1;29573 -1;34304 -1;29596 -1;34316 -1;36097 -1;40280 -1;31604 -1;3454\
    5 -1;39714 -1;40772 -1;39737 -1;40790 -1;44530 -1;44728 -1;38662 -1;45021 -1;41730 -1;4556\
    5 -1;41743 -1;45578 -1;43020 -1;46335 -1;45698 -1;45991 -1;46525 -1;46798 -1;46533 -1;4680\
    7 -1;46986 -1;47125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14128 B16320.0;23130 B16320.61;24064 B16320.62;29573 B16320.2;34304 B16320.4;29596 B16320\
      .34;34316 B16320.36;36097 B16320.6;40280 B16320.8;31604 B16320.67;34545 B16320.52;39714 \
      B16320.10;40772 B16320.12;39737 B16320.38;40790 B16320.40;44530 B16320.14;44728 B16320.1\
      6;38662 B16320.58;45021 B16320.60;41730 B16320.18;45565 B16320.20;41743 B16320.42;45578 \
      B16320.44;43020 B16320.22;46335 B16320.24;45698 B16320.68;45991 B16320.56;46525 B16320.2\
      6;46798 B16320.28;46533 B16320.46;46807 B16320.48;46986 B16320.30;47125 B16320.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14122 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-585645) 33554432, degreeTerms% "14122 1;14127 -\
    1;23406 -1;24064 -1;31880 -1;34304 -1;31884 -1;34316 -1;39864 -1;40280 -1;31974 -1;34545 -1;40\
    158 -1;40772 -1;40173 -1;40790 -1;44645 -1;44728 -1;44011 -1;45021 -1;45350 -1;45565 -1;45358 \
    -1;45578 -1;46259 -1;46335 -1;45835 -1;45991 -1;46678 -1;46798 -1;46703 -1;46807 -1;47063 -1;4\
    7125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14127 B16320.0;23406 B16320.65;24064 B16320.62;31880 B16320.3;34304 B16320.4;31884 B16320\
      .35;34316 B16320.36;39864 B16320.7;40280 B16320.8;31974 B16320.51;34545 B16320.52;40158 \
      B16320.11;40772 B16320.12;40173 B16320.39;40790 B16320.40;44645 B16320.15;44728 B16320.1\
      6;44011 B16320.59;45021 B16320.60;45350 B16320.19;45565 B16320.20;45358 B16320.43;45578 \
      B16320.44;46259 B16320.23;46335 B16320.24;45835 B16320.55;45991 B16320.56;46678 B16320.2\
      7;46798 B16320.28;46703 B16320.47;46807 B16320.48;47063 B16320.31;47125 B16320.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14122 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1056953) 67108864, degreeTerms% "14122 1;14\
    126 -1;26913 -1;29573 -1;31880 -1;34304 -1;33895 -1;36097 -1;39864 -1;40280 -1;38763 -1;39\
    714 -1;40158 -1;40772 -1;44242 -1;44530 -1;44645 -1;44728 -1;39610 -1;41730 -1;45350 -1;45\
    565 -1;42407 -1;43020 -1;46259 -1;46335 -1;46468 -1;46525 -1;46678 -1;46798 -1;46898 -1;46\
    986 -1;47063 -1;47125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14126 B16320.0;26913 B16320.1;29573 B16320.2;31880 B16320.3;34304 B16320.4;33895 B16320.5;3609\
    7 B16320.6;39864 B16320.7;40280 B16320.8;38763 B16320.9;39714 B16320.10;40158 B16320.11;40772 \
    B16320.12;44242 B16320.13;44530 B16320.14;44645 B16320.15;44728 B16320.16;39610 B16320.17;4173\
    0 B16320.18;45350 B16320.19;45565 B16320.20;42407 B16320.21;43020 B16320.22;46259 B16320.23;46\
    335 B16320.24;46468 B16320.25;46525 B16320.26;46678 B16320.27;46798 B16320.28;46898 B16320.29;\
    46986 B16320.30;47063 B16320.31;47125 B16320.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14122 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-347595) 33554432, degreeTerms% "14122 1;14125 -\
    1;26964 -1;29596 -1;31884 -1;34316 -1;33895 -1;36097 -1;39864 -1;40280 -1;38777 -1;39737 -1;40\
    173 -1;40790 -1;44242 -1;44530 -1;44645 -1;44728 -1;39663 -1;41743 -1;45358 -1;45578 -1;42407 \
    -1;43020 -1;46259 -1;46335 -1;46484 -1;46533 -1;46703 -1;46807 -1;46898 -1;46986 -1;47063 -1;4\
    7125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14125 B16320.0;26964 B16320.33;29596 B16320.34;31884 B16320.35;34316 B16320.36;33895 B163\
      20.5;36097 B16320.6;39864 B16320.7;40280 B16320.8;38777 B16320.37;39737 B16320.38;40173 \
      B16320.39;40790 B16320.40;44242 B16320.13;44530 B16320.14;44645 B16320.15;44728 B16320.1\
      6;39663 B16320.41;41743 B16320.42;45358 B16320.43;45578 B16320.44;42407 B16320.21;43020 \
      B16320.22;46259 B16320.23;46335 B16320.24;46484 B16320.45;46533 B16320.46;46703 B16320.4\
      7;46807 B16320.48;46898 B16320.29;46986 B16320.30;47063 B16320.31;47125 B16320.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14122 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-951643) 67108864, degreeTerms% "14122 1;14124 -\
    1;30811 -1;31604 -1;31974 -1;34545 -1;38763 -1;39714 -1;40158 -1;40772 -1;38777 -1;39737 -1;40\
    173 -1;40790 -1;44242 -1;44530 -1;44645 -1;44728 -1;44373 -1;45698 -1;45835 -1;45991 -1;46468 \
    -1;46525 -1;46678 -1;46798 -1;46484 -1;46533 -1;46703 -1;46807 -1;46898 -1;46986 -1;47063 -1;4\
    7125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14124 B16320.0;30811 B16320.49;31604 B16320.67;31974 B16320.51;34545 B16320.52;38763 B16320.9;\
    39714 B16320.10;40158 B16320.11;40772 B16320.12;38777 B16320.37;39737 B16320.38;40173 B16320.3\
    9;40790 B16320.40;44242 B16320.13;44530 B16320.14;44645 B16320.15;44728 B16320.16;44373 B16320\
    .53;45698 B16320.68;45835 B16320.55;45991 B16320.56;46468 B16320.25;46525 B16320.26;46678 B163\
    20.27;46798 B16320.28;46484 B16320.45;46533 B16320.46;46703 B16320.47;46807 B16320.48;46898 B1\
    6320.29;46986 B16320.30;47063 B16320.31;47125 B16320.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14122 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-130019) 8388608, degreeTerms% "14122 1;1412\
    3 -1;37876 -1;38662 -1;44011 -1;45021 -1;39610 -1;41730 -1;45350 -1;45565 -1;39663 -1;4174\
    3 -1;45358 -1;45578 -1;42407 -1;43020 -1;46259 -1;46335 -1;44373 -1;45698 -1;45835 -1;4599\
    1 -1;46468 -1;46525 -1;46678 -1;46798 -1;46484 -1;46533 -1;46703 -1;46807 -1;46898 -1;4698\
    6 -1;47063 -1;47125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14123 B16320.0;37876 B16320.57;38662 B16320.58;44011 B16320.59;45021 B16320.60;39610 B163\
      20.17;41730 B16320.18;45350 B16320.19;45565 B16320.20;39663 B16320.41;41743 B16320.42;45\
      358 B16320.43;45578 B16320.44;42407 B16320.21;43020 B16320.22;46259 B16320.23;46335 B163\
      20.24;44373 B16320.53;45698 B16320.68;45835 B16320.55;45991 B16320.56;46468 B16320.25;46\
      525 B16320.26;46678 B16320.27;46798 B16320.28;46484 B16320.45;46533 B16320.46;46703 B163\
      20.47;46807 B16320.48;46898 B16320.29;46986 B16320.30;47063 B16320.31;47125 B16320.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14129 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1894797) 67108864, degreeTerms% "14129 1;14\
    135 -1;23132 -1;24065 -1;29575 -1;34305 -1;29602 -1;34318 -1;36100 -1;40281 -1;31605 -1;34\
    546 -1;39715 -1;40773 -1;39739 -1;40792 -1;44531 -1;44729 -1;38679 -1;45034 -1;41735 -1;45\
    568 -1;41751 -1;45584 -1;43024 -1;46338 -1;45708 -1;45993 -1;46526 -1;46800 -1;46538 -1;46\
    813 -1;46991 -1;47130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14135 B16320.0;23132 B16320.61;24065 B16320.62;29575 B16320.2;34305 B16320.4;29602 B16320\
      .34;34318 B16320.36;36100 B16320.6;40281 B16320.8;31605 B16320.50;34546 B16320.52;39715 \
      B16320.10;40773 B16320.12;39739 B16320.38;40792 B16320.40;44531 B16320.14;44729 B16320.1\
      6;38679 B16320.58;45034 B16320.60;41735 B16320.18;45568 B16320.20;41751 B16320.42;45584 \
      B16320.44;43024 B16320.22;46338 B16320.24;45708 B16320.54;45993 B16320.56;46526 B16320.2\
      6;46800 B16320.28;46538 B16320.46;46813 B16320.48;46991 B16320.30;47130 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14129 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1708059) 67108864, degreeTerms% "14129 1;14\
    134 -1;23383 -1;24065 -1;31852 -1;34305 -1;31863 -1;34318 -1;39865 -1;40281 -1;31944 -1;34\
    546 -1;40113 -1;40773 -1;40127 -1;40792 -1;44646 -1;44729 -1;43996 -1;45034 -1;45349 -1;45\
    568 -1;45364 -1;45584 -1;46262 -1;46338 -1;45837 -1;45993 -1;46680 -1;46800 -1;46706 -1;46\
    813 -1;47068 -1;47130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14134 B16320.0;23383 B16320.65;24065 B16320.62;31852 B16320.71;34305 B16320.4;31863 B16320.35;\
    34318 B16320.36;39865 B16320.7;40281 B16320.8;31944 B16320.51;34546 B16320.52;40113 B16320.11;\
    40773 B16320.12;40127 B16320.39;40792 B16320.40;44646 B16320.15;44729 B16320.16;43996 B16320.5\
    9;45034 B16320.60;45349 B16320.72;45568 B16320.20;45364 B16320.43;45584 B16320.44;46262 B16320\
    .23;46338 B16320.24;45837 B16320.55;45993 B16320.56;46680 B16320.27;46800 B16320.28;46706 B163\
    20.47;46813 B16320.48;47068 B16320.31;47130 B16320.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14129 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2042149) 67108864, degreeTerms% "14129 1;14\
    133 -1;26906 -1;29575 -1;31852 -1;34305 -1;33887 -1;36100 -1;39865 -1;40281 -1;38761 -1;39\
    715 -1;40113 -1;40773 -1;44243 -1;44531 -1;44646 -1;44729 -1;39607 -1;41735 -1;45349 -1;45\
    568 -1;42400 -1;43024 -1;46262 -1;46338 -1;46466 -1;46526 -1;46680 -1;46800 -1;46903 -1;46\
    991 -1;47068 -1;47130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14133 B16320.0;26906 B16320.1;29575 B16320.2;31852 B16320.71;34305 B16320.4;33887 B16320.5;361\
    00 B16320.6;39865 B16320.7;40281 B16320.8;38761 B16320.73;39715 B16320.10;40113 B16320.11;4077\
    3 B16320.12;44243 B16320.13;44531 B16320.14;44646 B16320.15;44729 B16320.16;39607 B16320.17;41\
    735 B16320.18;45349 B16320.72;45568 B16320.20;42400 B16320.21;43024 B16320.22;46262 B16320.23;\
    46338 B16320.24;46466 B16320.74;46526 B16320.26;46680 B16320.27;46800 B16320.28;46903 B16320.2\
    9;46991 B16320.30;47068 B16320.31;47130 B16320.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14129 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-264225) 8388608, degreeTerms% "14129 1;1413\
    2 -1;26965 -1;29602 -1;31863 -1;34318 -1;33887 -1;36100 -1;39865 -1;40281 -1;38778 -1;3973\
    9 -1;40127 -1;40792 -1;44243 -1;44531 -1;44646 -1;44729 -1;39684 -1;41751 -1;45364 -1;4558\
    4 -1;42400 -1;43024 -1;46262 -1;46338 -1;46485 -1;46538 -1;46706 -1;46813 -1;46903 -1;4699\
    1 -1;47068 -1;47130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14132 B16320.0;26965 B16320.33;29602 B16320.34;31863 B16320.35;34318 B16320.36;33887 B163\
      20.5;36100 B16320.6;39865 B16320.7;40281 B16320.8;38778 B16320.37;39739 B16320.38;40127 \
      B16320.39;40792 B16320.40;44243 B16320.13;44531 B16320.14;44646 B16320.15;44729 B16320.1\
      6;39684 B16320.41;41751 B16320.42;45364 B16320.43;45584 B16320.44;42400 B16320.21;43024 \
      B16320.22;46262 B16320.23;46338 B16320.24;46485 B16320.45;46538 B16320.46;46706 B16320.4\
      7;46813 B16320.48;46903 B16320.29;46991 B16320.30;47068 B16320.31;47130 B16320.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14129 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1661353) 67108864, degreeTerms% "14129 1;1\
    4131 -1;30812 -1;31605 -1;31944 -1;34546 -1;38761 -1;39715 -1;40113 -1;40773 -1;38778 -1;3\
    9739 -1;40127 -1;40792 -1;44243 -1;44531 -1;44646 -1;44729 -1;44393 -1;45708 -1;45837 -1;4\
    5993 -1;46466 -1;46526 -1;46680 -1;46800 -1;46485 -1;46538 -1;46706 -1;46813 -1;46903 -1;4\
    6991 -1;47068 -1;47130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14131 B16320.0;30812 B16320.49;31605 B16320.50;31944 B16320.51;34546 B16320.52;38761 B163\
      20.73;39715 B16320.10;40113 B16320.11;40773 B16320.12;38778 B16320.37;39739 B16320.38;40\
      127 B16320.39;40792 B16320.40;44243 B16320.13;44531 B16320.14;44646 B16320.15;44729 B163\
      20.16;44393 B16320.53;45708 B16320.54;45837 B16320.55;45993 B16320.56;46466 B16320.74;46\
      526 B16320.26;46680 B16320.27;46800 B16320.28;46485 B16320.45;46538 B16320.46;46706 B163\
      20.47;46813 B16320.48;46903 B16320.29;46991 B16320.30;47068 B16320.31;47130 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14129 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1100097) 33554432, degreeTerms% "14129 1;1\
    4130 -1;37902 -1;38679 -1;43996 -1;45034 -1;39607 -1;41735 -1;45349 -1;45568 -1;39684 -1;4\
    1751 -1;45364 -1;45584 -1;42400 -1;43024 -1;46262 -1;46338 -1;44393 -1;45708 -1;45837 -1;4\
    5993 -1;46466 -1;46526 -1;46680 -1;46800 -1;46485 -1;46538 -1;46706 -1;46813 -1;46903 -1;4\
    6991 -1;47068 -1;47130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14130 B16320.0;37902 B16320.57;38679 B16320.58;43996 B16320.59;45034 B16320.60;39607 B163\
      20.17;41735 B16320.18;45349 B16320.72;45568 B16320.20;39684 B16320.41;41751 B16320.42;45\
      364 B16320.43;45584 B16320.44;42400 B16320.21;43024 B16320.22;46262 B16320.23;46338 B163\
      20.24;44393 B16320.53;45708 B16320.54;45837 B16320.55;45993 B16320.56;46466 B16320.74;46\
      526 B16320.26;46680 B16320.27;46800 B16320.28;46485 B16320.45;46538 B16320.46;46706 B163\
      20.47;46813 B16320.48;46903 B16320.29;46991 B16320.30;47068 B16320.31;47130 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14136 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-214303) 16777216, degreeTerms% "14136 1;14\
    142 -1;23133 -1;24066 -1;29579 -1;34306 -1;29598 -1;34317 -1;36102 -1;40282 -1;31606 -1;34\
    547 -1;39716 -1;40774 -1;39738 -1;40791 -1;44532 -1;44730 -1;38681 -1;45035 -1;41738 -1;45\
    571 -1;41748 -1;45581 -1;43026 -1;46340 -1;45709 -1;45994 -1;46527 -1;46801 -1;46537 -1;46\
    812 -1;46992 -1;47131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14142 B16320.0;23133 B16320.61;24066 B16320.62;29579 B16320.2;34306 B16320.4;29598 B16320\
      .34;34317 B16320.36;36102 B16320.6;40282 B16320.8;31606 B16320.50;34547 B16320.52;39716 \
      B16320.10;40774 B16320.12;39738 B16320.38;40791 B16320.40;44532 B16320.14;44730 B16320.1\
      6;38681 B16320.58;45035 B16320.60;41738 B16320.18;45571 B16320.20;41748 B16320.42;45581 \
      B16320.44;43026 B16320.22;46340 B16320.24;45709 B16320.54;45994 B16320.56;46527 B16320.2\
      6;46801 B16320.28;46537 B16320.46;46812 B16320.48;46992 B16320.30;47131 B16320.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14136 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-696599) 67108864, degreeTerms% "14136 1;14\
    141 -1;23384 -1;24066 -1;31862 -1;34306 -1;31856 -1;34317 -1;39866 -1;40282 -1;31945 -1;34\
    547 -1;40125 -1;40774 -1;40115 -1;40791 -1;44647 -1;44730 -1;43997 -1;45035 -1;45352 -1;45\
    571 -1;45361 -1;45581 -1;46265 -1;46340 -1;45838 -1;45994 -1;46681 -1;46801 -1;46705 -1;46\
    812 -1;47069 -1;47131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14141 B16320.0;23384 B16320.75;24066 B16320.62;31862 B16320.3;34306 B16320.4;31856 B16320\
      .76;34317 B16320.36;39866 B16320.7;40282 B16320.8;31945 B16320.77;34547 B16320.52;40125 \
      B16320.11;40774 B16320.12;40115 B16320.39;40791 B16320.40;44647 B16320.15;44730 B16320.1\
      6;43997 B16320.78;45035 B16320.60;45352 B16320.19;45571 B16320.20;45361 B16320.43;45581 \
      B16320.44;46265 B16320.23;46340 B16320.24;45838 B16320.55;45994 B16320.56;46681 B16320.2\
      7;46801 B16320.28;46705 B16320.47;46812 B16320.48;47069 B16320.31;47131 B16320.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14136 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-390897) 33554432, degreeTerms% "14136 1;14\
    140 -1;26914 -1;29579 -1;31862 -1;34306 -1;33891 -1;36102 -1;39866 -1;40282 -1;38764 -1;39\
    716 -1;40125 -1;40774 -1;44244 -1;44532 -1;44647 -1;44730 -1;39616 -1;41738 -1;45352 -1;45\
    571 -1;42404 -1;43026 -1;46265 -1;46340 -1;46469 -1;46527 -1;46681 -1;46801 -1;46904 -1;46\
    992 -1;47069 -1;47131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14140 B16320.0;26914 B16320.1;29579 B16320.2;31862 B16320.3;34306 B16320.4;33891 B16320.5;3610\
    2 B16320.6;39866 B16320.7;40282 B16320.8;38764 B16320.9;39716 B16320.10;40125 B16320.11;40774 \
    B16320.12;44244 B16320.13;44532 B16320.14;44647 B16320.15;44730 B16320.16;39616 B16320.17;4173\
    8 B16320.18;45352 B16320.19;45571 B16320.20;42404 B16320.21;43026 B16320.22;46265 B16320.23;46\
    340 B16320.24;46469 B16320.25;46527 B16320.26;46681 B16320.27;46801 B16320.28;46904 B16320.29;\
    46992 B16320.30;47069 B16320.31;47131 B16320.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14136 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-84479) 8388608, degreeTerms% "14136 1;1413\
    9 -1;26922 -1;29598 -1;31856 -1;34317 -1;33891 -1;36102 -1;39866 -1;40282 -1;38772 -1;3973\
    8 -1;40115 -1;40791 -1;44244 -1;44532 -1;44647 -1;44730 -1;39636 -1;41748 -1;45361 -1;4558\
    1 -1;42404 -1;43026 -1;46265 -1;46340 -1;46481 -1;46537 -1;46705 -1;46812 -1;46904 -1;4699\
    2 -1;47069 -1;47131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14139 B16320.0;26922 B16320.33;29598 B16320.34;31856 B16320.76;34317 B16320.36;33891 B163\
      20.5;36102 B16320.6;39866 B16320.7;40282 B16320.8;38772 B16320.79;39738 B16320.38;40115 \
      B16320.39;40791 B16320.40;44244 B16320.13;44532 B16320.14;44647 B16320.15;44730 B16320.1\
      6;39636 B16320.41;41748 B16320.42;45361 B16320.43;45581 B16320.44;42404 B16320.21;43026 \
      B16320.22;46265 B16320.23;46340 B16320.24;46481 B16320.80;46537 B16320.46;46705 B16320.4\
      7;46812 B16320.48;46904 B16320.29;46992 B16320.30;47069 B16320.31;47131 B16320.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16352


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14136 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1932791) 67108864, degreeTerms% "14136 1;14\
    138 -1;30813 -1;31606 -1;31945 -1;34547 -1;38764 -1;39716 -1;40125 -1;40774 -1;38772 -1;39\
    738 -1;40115 -1;40791 -1;44244 -1;44532 -1;44647 -1;44730 -1;44394 -1;45709 -1;45838 -1;45\
    994 -1;46469 -1;46527 -1;46681 -1;46801 -1;46481 -1;46537 -1;46705 -1;46812 -1;46904 -1;46\
    992 -1;47069 -1;47131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14138 B16320.0;30813 B16320.49;31606 B16320.50;31945 B16320.77;34547 B16320.52;38764 B16320.9;\
    39716 B16320.10;40125 B16320.11;40774 B16320.12;38772 B16320.79;39738 B16320.38;40115 B16320.3\
    9;40791 B16320.40;44244 B16320.13;44532 B16320.14;44647 B16320.15;44730 B16320.16;44394 B16320\
    .53;45709 B16320.54;45838 B16320.55;45994 B16320.56;46469 B16320.25;46527 B16320.26;46681 B163\
    20.27;46801 B16320.28;46481 B16320.80;46537 B16320.46;46705 B16320.47;46812 B16320.48;46904 B1\
    6320.29;46992 B16320.30;47069 B16320.31;47131 B16320.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14136 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1101357) 33554432, degreeTerms% "14136 1;14\
    137 -1;37904 -1;38681 -1;43997 -1;45035 -1;39616 -1;41738 -1;45352 -1;45571 -1;39636 -1;41\
    748 -1;45361 -1;45581 -1;42404 -1;43026 -1;46265 -1;46340 -1;44394 -1;45709 -1;45838 -1;45\
    994 -1;46469 -1;46527 -1;46681 -1;46801 -1;46481 -1;46537 -1;46705 -1;46812 -1;46904 -1;46\
    992 -1;47069 -1;47131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14137 B16320.0;37904 B16320.57;38681 B16320.58;43997 B16320.78;45035 B16320.60;39616 B163\
      20.17;41738 B16320.18;45352 B16320.19;45571 B16320.20;39636 B16320.41;41748 B16320.42;45\
      361 B16320.43;45581 B16320.44;42404 B16320.21;43026 B16320.22;46265 B16320.23;46340 B163\
      20.24;44394 B16320.53;45709 B16320.54;45838 B16320.55;45994 B16320.56;46469 B16320.25;46\
      527 B16320.26;46681 B16320.27;46801 B16320.28;46481 B16320.80;46537 B16320.46;46705 B163\
      20.47;46812 B16320.48;46904 B16320.29;46992 B16320.30;47069 B16320.31;47131 B16320.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14143 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-658779) 33554432, degreeTerms% "14143 1;14149 -\
    1;23134 -1;24067 -1;29580 -1;34308 -1;29603 -1;34320 -1;36104 -1;40284 -1;31607 -1;34549 -1;39\
    717 -1;40775 -1;39740 -1;40794 -1;44533 -1;44731 -1;38676 -1;45033 -1;41740 -1;45574 -1;41753 \
    -1;45587 -1;43028 -1;46343 -1;45710 -1;45995 -1;46528 -1;46802 -1;46539 -1;46814 -1;46993 -1;4\
    7132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14149 B16320.0;23134 B16320.61;24067 B16320.62;29580 B16320.2;34308 B16320.4;29603 B16320\
      .34;34320 B16320.36;36104 B16320.6;40284 B16320.8;31607 B16320.50;34549 B16320.52;39717 \
      B16320.10;40775 B16320.12;39740 B16320.38;40794 B16320.40;44533 B16320.14;44731 B16320.1\
      6;38676 B16320.58;45033 B16320.60;41740 B16320.18;45574 B16320.20;41753 B16320.42;45587 \
      B16320.44;43028 B16320.22;46343 B16320.24;45710 B16320.54;45995 B16320.56;46528 B16320.2\
      6;46802 B16320.28;46539 B16320.46;46814 B16320.48;46993 B16320.30;47132 B16320.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14143 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-817507) 67108864, degreeTerms% "14143 1;14148 -\
    1;23392 -1;24067 -1;31869 -1;34308 -1;31873 -1;34320 -1;39868 -1;40284 -1;31961 -1;34549 -1;40\
    146 -1;40775 -1;40148 -1;40794 -1;44649 -1;44731 -1;43978 -1;45033 -1;45354 -1;45574 -1;45367 \
    -1;45587 -1;46269 -1;46343 -1;45839 -1;45995 -1;46682 -1;46802 -1;46707 -1;46814 -1;47070 -1;4\
    7132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14148 B16320.0;23392 B16320.65;24067 B16320.62;31869 B16320.71;34308 B16320.4;31873 B16320.76;\
    34320 B16320.36;39868 B16320.7;40284 B16320.8;31961 B16320.51;34549 B16320.52;40146 B16320.11;\
    40775 B16320.12;40148 B16320.39;40794 B16320.40;44649 B16320.15;44731 B16320.16;43978 B16320.5\
    9;45033 B16320.60;45354 B16320.72;45574 B16320.20;45367 B16320.43;45587 B16320.44;46269 B16320\
    .23;46343 B16320.24;45839 B16320.55;45995 B16320.56;46682 B16320.27;46802 B16320.28;46707 B163\
    20.47;46814 B16320.48;47070 B16320.31;47132 B16320.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14143 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-532875) 33554432, degreeTerms% "14143 1;14147 -\
    1;26915 -1;29580 -1;31869 -1;34308 -1;33897 -1;36104 -1;39868 -1;40284 -1;38765 -1;39717 -1;40\
    146 -1;40775 -1;44245 -1;44533 -1;44649 -1;44731 -1;39611 -1;41740 -1;45354 -1;45574 -1;42410 \
    -1;43028 -1;46269 -1;46343 -1;46470 -1;46528 -1;46682 -1;46802 -1;46905 -1;46993 -1;47070 -1;4\
    7132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14147 B16320.0;26915 B16320.1;29580 B16320.2;31869 B16320.71;34308 B16320.4;33897 B16320.5;361\
    04 B16320.6;39868 B16320.7;40284 B16320.8;38765 B16320.9;39717 B16320.10;40146 B16320.11;4077\
    5 B16320.12;44245 B16320.13;44533 B16320.14;44649 B16320.15;44731 B16320.16;39611 B16320.17;41\
    740 B16320.18;45354 B16320.72;45574 B16320.20;42410 B16320.21;43028 B16320.22;46269 B16320.23;\
    46343 B16320.24;46470 B16320.25;46528 B16320.26;46682 B16320.27;46802 B16320.28;46905 B16320.2\
    9;46993 B16320.30;47070 B16320.31;47132 B16320.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14143 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-796101) 67108864, degreeTerms% "14143 1;14146 -\
    1;26966 -1;29603 -1;31873 -1;34320 -1;33897 -1;36104 -1;39868 -1;40284 -1;38779 -1;39740 -1;40\
    148 -1;40794 -1;44245 -1;44533 -1;44649 -1;44731 -1;39670 -1;41753 -1;45367 -1;45587 -1;42410 \
    -1;43028 -1;46269 -1;46343 -1;46486 -1;46539 -1;46707 -1;46814 -1;46905 -1;46993 -1;47070 -1;4\
    7132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14146 B16320.0;26966 B16320.33;29603 B16320.34;31873 B16320.76;34320 B16320.36;33897 B163\
      20.5;36104 B16320.6;39868 B16320.7;40284 B16320.8;38779 B16320.37;39740 B16320.38;40148 \
      B16320.39;40794 B16320.40;44245 B16320.13;44533 B16320.14;44649 B16320.15;44731 B16320.1\
      6;39670 B16320.41;41753 B16320.42;45367 B16320.43;45587 B16320.44;42410 B16320.21;43028 \
      B16320.22;46269 B16320.23;46343 B16320.24;46486 B16320.45;46539 B16320.46;46707 B16320.4\
      7;46814 B16320.48;46905 B16320.29;46993 B16320.30;47070 B16320.31;47132 B16320.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14143 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-958669) 67108864, degreeTerms% "14143 1;14145 -\
    1;30814 -1;31607 -1;31961 -1;34549 -1;38765 -1;39717 -1;40146 -1;40775 -1;38779 -1;39740 -1;40\
    148 -1;40794 -1;44245 -1;44533 -1;44649 -1;44731 -1;44379 -1;45710 -1;45839 -1;45995 -1;46470 \
    -1;46528 -1;46682 -1;46802 -1;46486 -1;46539 -1;46707 -1;46814 -1;46905 -1;46993 -1;47070 -1;4\
    7132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14145 B16320.0;30814 B16320.49;31607 B16320.50;31961 B16320.51;34549 B16320.52;38765 B16320.9;\
    39717 B16320.10;40146 B16320.11;40775 B16320.12;38779 B16320.37;39740 B16320.38;40148 B16320.3\
    9;40794 B16320.40;44245 B16320.13;44533 B16320.14;44649 B16320.15;44731 B16320.16;44379 B16320\
    .53;45710 B16320.54;45839 B16320.55;45995 B16320.56;46470 B16320.25;46528 B16320.26;46682 B163\
    20.27;46802 B16320.28;46486 B16320.45;46539 B16320.46;46707 B16320.47;46814 B16320.48;46905 B1\
    6320.29;46993 B16320.30;47070 B16320.31;47132 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14143 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-179363) 16777216, degreeTerms% "14143 1;14144 -\
    1;37884 -1;38676 -1;43978 -1;45033 -1;39611 -1;41740 -1;45354 -1;45574 -1;39670 -1;41753 -1;45\
    367 -1;45587 -1;42410 -1;43028 -1;46269 -1;46343 -1;44379 -1;45710 -1;45839 -1;45995 -1;46470 \
    -1;46528 -1;46682 -1;46802 -1;46486 -1;46539 -1;46707 -1;46814 -1;46905 -1;46993 -1;47070 -1;4\
    7132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14144 B16320.0;37884 B16320.57;38676 B16320.58;43978 B16320.59;45033 B16320.60;39611 B163\
      20.17;41740 B16320.18;45354 B16320.72;45574 B16320.20;39670 B16320.41;41753 B16320.42;45\
      367 B16320.43;45587 B16320.44;42410 B16320.21;43028 B16320.22;46269 B16320.23;46343 B163\
      20.24;44379 B16320.53;45710 B16320.54;45839 B16320.55;45995 B16320.56;46470 B16320.25;46\
      528 B16320.26;46682 B16320.27;46802 B16320.28;46486 B16320.45;46539 B16320.46;46707 B163\
      20.47;46814 B16320.48;46905 B16320.29;46993 B16320.30;47070 B16320.31;47132 B16320.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14150 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-317603) 16777216, degreeTerms% "14150 1;14156 -\
    1;23135 -1;24068 -1;29576 -1;34309 -1;29599 -1;34321 -1;36099 -1;40285 -1;31608 -1;34553 -1;39\
    719 -1;40777 -1;39742 -1;40796 -1;44534 -1;44732 -1;38678 -1;45037 -1;41734 -1;45567 -1;41747 \
    -1;45580 -1;43023 -1;46337 -1;45712 -1;46000 -1;46529 -1;46803 -1;46540 -1;46815 -1;46994 -1;4\
    7133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14156 B16320.0;23135 B16320.61;24068 B16320.62;29576 B16320.2;34309 B16320.4;29599 B16320\
      .34;34321 B16320.36;36099 B16320.6;40285 B16320.8;31608 B16320.50;34553 B16320.52;39719 \
      B16320.10;40777 B16320.12;39742 B16320.38;40796 B16320.40;44534 B16320.14;44732 B16320.1\
      6;38678 B16320.58;45037 B16320.60;41734 B16320.18;45567 B16320.20;41747 B16320.42;45580 \
      B16320.44;43023 B16320.22;46337 B16320.24;45712 B16320.54;46000 B16320.56;46529 B16320.6\
      3;46803 B16320.64;46540 B16320.46;46815 B16320.48;46994 B16320.30;47133 B16320.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14150 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1067331) 67108864, degreeTerms% "14150 1;14\
    155 -1;23407 -1;24068 -1;31878 -1;34309 -1;31885 -1;34321 -1;39869 -1;40285 -1;31978 -1;34\
    553 -1;40160 -1;40777 -1;40175 -1;40796 -1;44650 -1;44732 -1;44023 -1;45037 -1;45348 -1;45\
    567 -1;45360 -1;45580 -1;46261 -1;46337 -1;45844 -1;46000 -1;46687 -1;46803 -1;46712 -1;46\
    815 -1;47071 -1;47133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14155 B16320.0;23407 B16320.65;24068 B16320.62;31878 B16320.71;34309 B16320.4;31885 B16320.35;\
    34321 B16320.36;39869 B16320.7;40285 B16320.8;31978 B16320.51;34553 B16320.52;40160 B16320.11;\
    40777 B16320.12;40175 B16320.39;40796 B16320.40;44650 B16320.15;44732 B16320.16;44023 B16320.5\
    9;45037 B16320.60;45348 B16320.72;45567 B16320.20;45360 B16320.43;45580 B16320.44;46261 B16320\
    .23;46337 B16320.24;45844 B16320.55;46000 B16320.56;46687 B16320.27;46803 B16320.64;46712 B163\
    20.47;46815 B16320.48;47071 B16320.31;47133 B16320.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14150 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-122305) 8388608, degreeTerms% "14150 1;14154 -\
    1;26907 -1;29576 -1;31878 -1;34309 -1;33878 -1;36099 -1;39869 -1;40285 -1;38762 -1;39719 -1;40\
    160 -1;40777 -1;44246 -1;44534 -1;44650 -1;44732 -1;39606 -1;41734 -1;45348 -1;45567 -1;42390 \
    -1;43023 -1;46261 -1;46337 -1;46467 -1;46529 -1;46687 -1;46803 -1;46906 -1;46994 -1;47071 -1;4\
    7133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14154 B16320.0;26907 B16320.1;29576 B16320.2;31878 B16320.71;34309 B16320.4;33878 B16320.5;360\
    99 B16320.6;39869 B16320.7;40285 B16320.8;38762 B16320.73;39719 B16320.10;40160 B16320.11;4077\
    7 B16320.12;44246 B16320.13;44534 B16320.14;44650 B16320.15;44732 B16320.16;39606 B16320.17;41\
    734 B16320.18;45348 B16320.72;45567 B16320.20;42390 B16320.21;43023 B16320.22;46261 B16320.23;\
    46337 B16320.24;46467 B16320.74;46529 B16320.63;46687 B16320.27;46803 B16320.64;46906 B16320.2\
    9;46994 B16320.30;47071 B16320.31;47133 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14150 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1143181) 67108864, degreeTerms% "14150 1;1\
    4153 -1;26932 -1;29599 -1;31885 -1;34321 -1;33878 -1;36099 -1;39869 -1;40285 -1;38780 -1;3\
    9742 -1;40175 -1;40796 -1;44246 -1;44534 -1;44650 -1;44732 -1;39625 -1;41747 -1;45360 -1;4\
    5580 -1;42390 -1;43023 -1;46261 -1;46337 -1;46490 -1;46540 -1;46712 -1;46815 -1;46906 -1;4\
    6994 -1;47071 -1;47133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14153 B16320.0;26932 B16320.33;29599 B16320.34;31885 B16320.35;34321 B16320.36;33878 B163\
      20.5;36099 B16320.6;39869 B16320.7;40285 B16320.8;38780 B16320.37;39742 B16320.38;40175 \
      B16320.39;40796 B16320.40;44246 B16320.13;44534 B16320.14;44650 B16320.15;44732 B16320.1\
      6;39625 B16320.41;41747 B16320.42;45360 B16320.43;45580 B16320.44;42390 B16320.21;43023 \
      B16320.22;46261 B16320.23;46337 B16320.24;46490 B16320.45;46540 B16320.46;46712 B16320.4\
      7;46815 B16320.48;46906 B16320.29;46994 B16320.30;47071 B16320.31;47133 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14150 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1085473) 67108864, degreeTerms% "14150 1;1\
    4152 -1;30815 -1;31608 -1;31978 -1;34553 -1;38762 -1;39719 -1;40160 -1;40777 -1;38780 -1;3\
    9742 -1;40175 -1;40796 -1;44246 -1;44534 -1;44650 -1;44732 -1;44395 -1;45712 -1;45844 -1;4\
    6000 -1;46467 -1;46529 -1;46687 -1;46803 -1;46490 -1;46540 -1;46712 -1;46815 -1;46906 -1;4\
    6994 -1;47071 -1;47133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14152 B16320.0;30815 B16320.49;31608 B16320.50;31978 B16320.51;34553 B16320.52;38762 B163\
      20.73;39719 B16320.10;40160 B16320.11;40777 B16320.12;38780 B16320.37;39742 B16320.38;40\
      175 B16320.39;40796 B16320.40;44246 B16320.13;44534 B16320.14;44650 B16320.15;44732 B163\
      20.16;44395 B16320.53;45712 B16320.54;45844 B16320.55;46000 B16320.56;46467 B16320.74;46\
      529 B16320.63;46687 B16320.27;46803 B16320.64;46490 B16320.45;46540 B16320.46;46712 B163\
      20.47;46815 B16320.48;46906 B16320.29;46994 B16320.30;47071 B16320.31;47133 B16320.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14150 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1201373) 67108864, degreeTerms% "14150 1;1\
    4151 -1;37901 -1;38678 -1;44023 -1;45037 -1;39606 -1;41734 -1;45348 -1;45567 -1;39625 -1;4\
    1747 -1;45360 -1;45580 -1;42390 -1;43023 -1;46261 -1;46337 -1;44395 -1;45712 -1;45844 -1;4\
    6000 -1;46467 -1;46529 -1;46687 -1;46803 -1;46490 -1;46540 -1;46712 -1;46815 -1;46906 -1;4\
    6994 -1;47071 -1;47133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14151 B16320.0;37901 B16320.57;38678 B16320.58;44023 B16320.59;45037 B16320.60;39606 B163\
      20.17;41734 B16320.18;45348 B16320.72;45567 B16320.20;39625 B16320.41;41747 B16320.42;45\
      360 B16320.43;45580 B16320.44;42390 B16320.21;43023 B16320.22;46261 B16320.23;46337 B163\
      20.24;44395 B16320.53;45712 B16320.54;45844 B16320.55;46000 B16320.56;46467 B16320.74;46\
      529 B16320.63;46687 B16320.27;46803 B16320.64;46490 B16320.45;46540 B16320.46;46712 B163\
      20.47;46815 B16320.48;46906 B16320.29;46994 B16320.30;47071 B16320.31;47133 B16320.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14157 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-913669) 67108864, degreeTerms% "14157 1;14\
    163 -1;23136 -1;24069 -1;29577 -1;34310 -1;29604 -1;34324 -1;36101 -1;40287 -1;31605 -1;34\
    550 -1;39718 -1;40776 -1;39744 -1;40798 -1;44535 -1;44733 -1;38680 -1;45038 -1;41737 -1;45\
    570 -1;41752 -1;45585 -1;43025 -1;46339 -1;45708 -1;45998 -1;46529 -1;46803 -1;46542 -1;46\
    817 -1;46995 -1;47134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14163 B16320.0;23136 B16320.61;24069 B16320.62;29577 B16320.2;34310 B16320.4;29604 B16320\
      .34;34324 B16320.36;36101 B16320.6;40287 B16320.8;31605 B16320.67;34550 B16320.52;39718 \
      B16320.10;40776 B16320.12;39744 B16320.38;40798 B16320.40;44535 B16320.14;44733 B16320.1\
      6;38680 B16320.58;45038 B16320.60;41737 B16320.18;45570 B16320.20;41752 B16320.42;45585 \
      B16320.44;43025 B16320.22;46339 B16320.24;45708 B16320.68;45998 B16320.56;46529 B16320.2\
      6;46803 B16320.28;46542 B16320.46;46817 B16320.48;46995 B16320.30;47134 B16320.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14157 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-267427) 33554432, degreeTerms% "14157 1;14\
    162 -1;23408 -1;24069 -1;31879 -1;34310 -1;31888 -1;34324 -1;39871 -1;40287 -1;31975 -1;34\
    550 -1;40159 -1;40776 -1;40177 -1;40798 -1;44652 -1;44733 -1;44024 -1;45038 -1;45351 -1;45\
    570 -1;45365 -1;45585 -1;46264 -1;46339 -1;45842 -1;45998 -1;46686 -1;46803 -1;46713 -1;46\
    817 -1;47072 -1;47134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14162 B16320.0;23408 B16320.65;24069 B16320.62;31879 B16320.71;34310 B16320.4;31888 B16320.35;\
    34324 B16320.36;39871 B16320.7;40287 B16320.8;31975 B16320.51;34550 B16320.52;40159 B16320.11;\
    40776 B16320.12;40177 B16320.39;40798 B16320.40;44652 B16320.15;44733 B16320.16;44024 B16320.5\
    9;45038 B16320.60;45351 B16320.72;45570 B16320.20;45365 B16320.43;45585 B16320.44;46264 B16320\
    .23;46339 B16320.24;45842 B16320.55;45998 B16320.56;46686 B16320.27;46803 B16320.28;46713 B163\
    20.47;46817 B16320.48;47072 B16320.31;47134 B16320.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16368


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14157 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-471983) 33554432, degreeTerms% "14157 1;14161 -\
    1;26908 -1;29577 -1;31879 -1;34310 -1;33888 -1;36101 -1;39871 -1;40287 -1;38748 -1;39718 -1;40\
    159 -1;40776 -1;44247 -1;44535 -1;44652 -1;44733 -1;39608 -1;41737 -1;45351 -1;45570 -1;42402 \
    -1;43025 -1;46264 -1;46339 -1;46452 -1;46529 -1;46686 -1;46803 -1;46907 -1;46995 -1;47072 -1;4\
    7134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14161 B16320.0;26908 B16320.1;29577 B16320.2;31879 B16320.71;34310 B16320.4;33888 B16320.5;361\
    01 B16320.6;39871 B16320.7;40287 B16320.8;38748 B16320.73;39718 B16320.10;40159 B16320.11;4077\
    6 B16320.12;44247 B16320.13;44535 B16320.14;44652 B16320.15;44733 B16320.16;39608 B16320.17;41\
    737 B16320.18;45351 B16320.72;45570 B16320.20;42402 B16320.21;43025 B16320.22;46264 B16320.23;\
    46339 B16320.24;46452 B16320.74;46529 B16320.26;46686 B16320.27;46803 B16320.28;46907 B16320.2\
    9;46995 B16320.30;47072 B16320.31;47134 B16320.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14157 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-916373) 67108864, degreeTerms% "14157 1;14160 -\
    1;26967 -1;29604 -1;31888 -1;34324 -1;33888 -1;36101 -1;39871 -1;40287 -1;38782 -1;39744 -1;40\
    177 -1;40798 -1;44247 -1;44535 -1;44652 -1;44733 -1;39685 -1;41752 -1;45365 -1;45585 -1;42402 \
    -1;43025 -1;46264 -1;46339 -1;46491 -1;46542 -1;46713 -1;46817 -1;46907 -1;46995 -1;47072 -1;4\
    7134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14160 B16320.0;26967 B16320.33;29604 B16320.34;31888 B16320.35;34324 B16320.36;33888 B163\
      20.5;36101 B16320.6;39871 B16320.7;40287 B16320.8;38782 B16320.37;39744 B16320.38;40177 \
      B16320.39;40798 B16320.40;44247 B16320.13;44535 B16320.14;44652 B16320.15;44733 B16320.1\
      6;39685 B16320.41;41752 B16320.42;45365 B16320.43;45585 B16320.44;42402 B16320.21;43025 \
      B16320.22;46264 B16320.23;46339 B16320.24;46491 B16320.45;46542 B16320.46;46713 B16320.4\
      7;46817 B16320.48;46907 B16320.29;46995 B16320.30;47072 B16320.31;47134 B16320.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14157 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-627023) 67108864, degreeTerms% "14157 1;14159 -\
    1;30789 -1;31605 -1;31975 -1;34550 -1;38748 -1;39718 -1;40159 -1;40776 -1;38782 -1;39744 -1;40\
    177 -1;40798 -1;44247 -1;44535 -1;44652 -1;44733 -1;44356 -1;45708 -1;45842 -1;45998 -1;46452 \
    -1;46529 -1;46686 -1;46803 -1;46491 -1;46542 -1;46713 -1;46817 -1;46907 -1;46995 -1;47072 -1;4\
    7134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14159 B16320.0;30789 B16320.49;31605 B16320.67;31975 B16320.51;34550 B16320.52;38748 B163\
      20.73;39718 B16320.10;40159 B16320.11;40776 B16320.12;38782 B16320.37;39744 B16320.38;40\
      177 B16320.39;40798 B16320.40;44247 B16320.13;44535 B16320.14;44652 B16320.15;44733 B163\
      20.16;44356 B16320.53;45708 B16320.68;45842 B16320.55;45998 B16320.56;46452 B16320.74;46\
      529 B16320.26;46686 B16320.27;46803 B16320.28;46491 B16320.45;46542 B16320.46;46713 B163\
      20.47;46817 B16320.48;46907 B16320.29;46995 B16320.30;47072 B16320.31;47134 B16320.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14157 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-992399) 67108864, degreeTerms% "14157 1;14158 -\
    1;37903 -1;38680 -1;44024 -1;45038 -1;39608 -1;41737 -1;45351 -1;45570 -1;39685 -1;41752 -1;45\
    365 -1;45585 -1;42402 -1;43025 -1;46264 -1;46339 -1;44356 -1;45708 -1;45842 -1;45998 -1;46452 \
    -1;46529 -1;46686 -1;46803 -1;46491 -1;46542 -1;46713 -1;46817 -1;46907 -1;46995 -1;47072 -1;4\
    7134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14158 B16320.0;37903 B16320.57;38680 B16320.58;44024 B16320.59;45038 B16320.60;39608 B163\
      20.17;41737 B16320.18;45351 B16320.72;45570 B16320.20;39685 B16320.41;41752 B16320.42;45\
      365 B16320.43;45585 B16320.44;42402 B16320.21;43025 B16320.22;46264 B16320.23;46339 B163\
      20.24;44356 B16320.53;45708 B16320.68;45842 B16320.55;45998 B16320.56;46452 B16320.74;46\
      529 B16320.26;46686 B16320.27;46803 B16320.28;46491 B16320.45;46542 B16320.46;46713 B163\
      20.47;46817 B16320.48;46907 B16320.29;46995 B16320.30;47072 B16320.31;47134 B16320.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14164 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-611389) 67108864, degreeTerms% "14164 1;14170 -\
    1;23137 -1;24070 -1;29581 -1;34312 -1;29600 -1;34322 -1;36103 -1;40289 -1;31606 -1;34551 -1;39\
    721 -1;40778 -1;39741 -1;40795 -1;44536 -1;44735 -1;38682 -1;45039 -1;41739 -1;45572 -1;41750 \
    -1;45583 -1;43027 -1;46341 -1;45709 -1;45999 -1;46530 -1;46804 -1;46541 -1;46816 -1;46996 -1;4\
    7135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14170 B16320.0;23137 B16320.61;24070 B16320.62;29581 B16320.2;34312 B16320.4;29600 B16320\
      .34;34322 B16320.36;36103 B16320.6;40289 B16320.8;31606 B16320.67;34551 B16320.52;39721 \
      B16320.10;40778 B16320.12;39741 B16320.38;40795 B16320.40;44536 B16320.14;44735 B16320.1\
      6;38682 B16320.58;45039 B16320.60;41739 B16320.18;45572 B16320.20;41750 B16320.42;45583 \
      B16320.44;43027 B16320.22;46341 B16320.24;45709 B16320.68;45999 B16320.56;46530 B16320.2\
      6;46804 B16320.28;46541 B16320.46;46816 B16320.48;46996 B16320.30;47135 B16320.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14164 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-293031) 16777216, degreeTerms% "14164 1;14169 -\
    1;23409 -1;24070 -1;31881 -1;34312 -1;31886 -1;34322 -1;39873 -1;40289 -1;31976 -1;34551 -1;40\
    162 -1;40778 -1;40174 -1;40795 -1;44654 -1;44735 -1;44025 -1;45039 -1;45353 -1;45572 -1;45363 \
    -1;45583 -1;46267 -1;46341 -1;45843 -1;45999 -1;46688 -1;46804 -1;46711 -1;46816 -1;47073 -1;4\
    7135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14169 B16320.0;23409 B16320.65;24070 B16320.62;31881 B16320.3;34312 B16320.4;31886 B16320\
      .35;34322 B16320.36;39873 B16320.7;40289 B16320.8;31976 B16320.51;34551 B16320.52;40162 \
      B16320.11;40778 B16320.12;40174 B16320.39;40795 B16320.40;44654 B16320.15;44735 B16320.1\
      6;44025 B16320.59;45039 B16320.60;45353 B16320.19;45572 B16320.20;45363 B16320.43;45583 \
      B16320.44;46267 B16320.23;46341 B16320.24;45843 B16320.55;45999 B16320.56;46688 B16320.2\
      7;46804 B16320.28;46711 B16320.47;46816 B16320.48;47073 B16320.31;47135 B16320.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14164 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-89437) 8388608, degreeTerms% "14164 1;1416\
    8 -1;26916 -1;29581 -1;31881 -1;34312 -1;33892 -1;36103 -1;39873 -1;40289 -1;38764 -1;3972\
    1 -1;40162 -1;40778 -1;44249 -1;44536 -1;44654 -1;44735 -1;39617 -1;41739 -1;45353 -1;4557\
    2 -1;42406 -1;43027 -1;46267 -1;46341 -1;46469 -1;46530 -1;46688 -1;46804 -1;46908 -1;4699\
    6 -1;47073 -1;47135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14168 B16320.0;26916 B16320.1;29581 B16320.2;31881 B16320.3;34312 B16320.4;33892 B16320.5;3610\
    3 B16320.6;39873 B16320.7;40289 B16320.8;38764 B16320.73;39721 B16320.10;40162 B16320.11;4077\
    8 B16320.12;44249 B16320.13;44536 B16320.14;44654 B16320.15;44735 B16320.16;39617 B16320.17;41\
    739 B16320.18;45353 B16320.19;45572 B16320.20;42406 B16320.21;43027 B16320.22;46267 B16320.23;\
    46341 B16320.24;46469 B16320.74;46530 B16320.26;46688 B16320.27;46804 B16320.28;46908 B16320.2\
    9;46996 B16320.30;47073 B16320.31;47135 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14164 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3431) 262144, degreeTerms% "14164 1;14167 -1;26\
    941 -1;29600 -1;31886 -1;34322 -1;33892 -1;36103 -1;39873 -1;40289 -1;38756 -1;39741 -1;40174 \
    -1;40795 -1;44249 -1;44536 -1;44654 -1;44735 -1;39646 -1;41750 -1;45363 -1;45583 -1;42406 -1;4\
    3027 -1;46267 -1;46341 -1;46463 -1;46541 -1;46711 -1;46816 -1;46908 -1;46996 -1;47073 -1;4713\
    5 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14167 B16320.0;26941 B16320.33;29600 B16320.34;31886 B16320.35;34322 B16320.36;33892 B163\
      20.5;36103 B16320.6;39873 B16320.7;40289 B16320.8;38756 B16320.79;39741 B16320.38;40174 \
      B16320.39;40795 B16320.40;44249 B16320.13;44536 B16320.14;44654 B16320.15;44735 B16320.1\
      6;39646 B16320.41;41750 B16320.42;45363 B16320.43;45583 B16320.44;42406 B16320.21;43027 \
      B16320.22;46267 B16320.23;46341 B16320.24;46463 B16320.80;46541 B16320.46;46711 B16320.4\
      7;46816 B16320.48;46908 B16320.29;46996 B16320.30;47073 B16320.31;47135 B16320.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14164 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-143091) 16777216, degreeTerms% "14164 1;14166 -\
    1;30790 -1;31606 -1;31976 -1;34551 -1;38764 -1;39721 -1;40162 -1;40778 -1;38756 -1;39741 -1;40\
    174 -1;40795 -1;44249 -1;44536 -1;44654 -1;44735 -1;44357 -1;45709 -1;45843 -1;45999 -1;46469 \
    -1;46530 -1;46688 -1;46804 -1;46463 -1;46541 -1;46711 -1;46816 -1;46908 -1;46996 -1;47073 -1;4\
    7135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14166 B16320.0;30790 B16320.81;31606 B16320.67;31976 B16320.51;34551 B16320.52;38764 B163\
      20.73;39721 B16320.10;40162 B16320.11;40778 B16320.12;38756 B16320.79;39741 B16320.38;40\
      174 B16320.39;40795 B16320.40;44249 B16320.13;44536 B16320.14;44654 B16320.15;44735 B163\
      20.16;44357 B16320.82;45709 B16320.68;45843 B16320.55;45999 B16320.56;46469 B16320.74;46\
      530 B16320.26;46688 B16320.27;46804 B16320.28;46463 B16320.80;46541 B16320.46;46711 B163\
      20.47;46816 B16320.48;46908 B16320.29;46996 B16320.30;47073 B16320.31;47135 B16320.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14164 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-133075) 67108864, degreeTerms% "14164 1;14165 -\
    1;37905 -1;38682 -1;44025 -1;45039 -1;39617 -1;41739 -1;45353 -1;45572 -1;39646 -1;41750 -1;45\
    363 -1;45583 -1;42406 -1;43027 -1;46267 -1;46341 -1;44357 -1;45709 -1;45843 -1;45999 -1;46469 \
    -1;46530 -1;46688 -1;46804 -1;46463 -1;46541 -1;46711 -1;46816 -1;46908 -1;46996 -1;47073 -1;4\
    7135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14165 B16320.0;37905 B16320.57;38682 B16320.58;44025 B16320.59;45039 B16320.60;39617 B163\
      20.17;41739 B16320.18;45353 B16320.19;45572 B16320.20;39646 B16320.41;41750 B16320.42;45\
      363 B16320.43;45583 B16320.44;42406 B16320.21;43027 B16320.22;46267 B16320.23;46341 B163\
      20.24;44357 B16320.82;45709 B16320.68;45843 B16320.55;45999 B16320.56;46469 B16320.74;46\
      530 B16320.26;46688 B16320.27;46804 B16320.28;46463 B16320.80;46541 B16320.46;46711 B163\
      20.47;46816 B16320.48;46908 B16320.29;46996 B16320.30;47073 B16320.31;47135 B16320.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14171 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2084789) 67108864, degreeTerms% "14171 1;1\
    4176 -1;23138 -1;24071 -1;29605 -2;34325 -2;36118 -1;40299 -1;31592 -1;34532 -1;39723 -2;4\
    0779 -2;44538 -1;44736 -1;38691 -1;45040 -1;41788 -2;45589 -2;43045 -1;46344 -1;45686 -1;4\
    5979 -1;46531 -2;46805 -2;46997 -1;47136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14176 B16320.0;23138 B16320.61;24071 B16320.62;29605 B16320.2;34325 B16320.4;29605 B16320\
      .34;34325 B16320.36;36118 B16320.6;40299 B16320.8;31592 B16320.67;34532 B16320.52;39723 \
      B16320.10;40779 B16320.12;39723 B16320.38;40779 B16320.40;44538 B16320.14;44736 B16320.1\
      6;38691 B16320.58;45040 B16320.60;41788 B16320.18;45589 B16320.83;41788 B16320.42;45589 \
      B16320.84;43045 B16320.22;46344 B16320.85;45686 B16320.68;45979 B16320.56;46531 B16320.2\
      6;46805 B16320.28;46531 B16320.69;46805 B16320.70;46997 B16320.30;47136 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14171 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1202925) 67108864, degreeTerms% "14171 1;1\
    4175 -1;23410 -1;24071 -1;31889 -2;34325 -2;39874 -1;40299 -1;31966 -1;34532 -1;40164 -2;4\
    0779 -2;44656 -1;44736 -1;44026 -1;45040 -1;45389 -2;45589 -2;46290 -1;46344 -1;45823 -1;4\
    5979 -1;46689 -2;46805 -2;47074 -1;47136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14175 B16320.0;23410 B16320.65;24071 B16320.62;31889 B16320.3;34325 B16320.4;31889 B16320\
      .35;34325 B16320.36;39874 B16320.7;40299 B16320.8;31966 B16320.51;34532 B16320.52;40164 \
      B16320.11;40779 B16320.12;40164 B16320.39;40779 B16320.40;44656 B16320.15;44736 B16320.1\
      6;44026 B16320.59;45040 B16320.60;45389 B16320.19;45589 B16320.83;45389 B16320.43;45589 \
      B16320.84;46290 B16320.23;46344 B16320.85;45823 B16320.55;45979 B16320.56;46689 B16320.2\
      7;46805 B16320.28;46689 B16320.47;46805 B16320.70;47074 B16320.31;47136 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14171 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-537331) 33554432, degreeTerms% "14171 1;14\
    174 -1;26968 -1;29605 -1;31889 -1;34325 -1;33929 -1;36118 -1;39874 -1;40299 -1;38766 -1;39\
    723 -1;40164 -1;40779 -1;44252 -1;44538 -1;44656 -1;44736 -1;39690 -1;41788 -1;45389 -1;45\
    589 -1;42448 -1;43045 -1;46290 -1;46344 -1;46472 -1;46531 -1;46689 -1;46805 -1;46909 -1;46\
    997 -1;47074 -1;47136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14174 B16320.66;26968 B16320.1;29605 B16320.2;31889 B16320.3;34325 B16320.4;33929 B16320.5;361\
    18 B16320.6;39874 B16320.7;40299 B16320.8;38766 B16320.9;39723 B16320.10;40164 B16320.11;4077\
    9 B16320.12;44252 B16320.13;44538 B16320.14;44656 B16320.15;44736 B16320.16;39690 B16320.17;41\
    788 B16320.18;45389 B16320.19;45589 B16320.83;42448 B16320.21;43045 B16320.22;46290 B16320.23;\
    46344 B16320.85;46472 B16320.25;46531 B16320.26;46689 B16320.27;46805 B16320.28;46909 B16320.2\
    9;46997 B16320.30;47074 B16320.31;47136 B16320.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-537331) 33554432, degreeTerms% "14171 1;14\
    174 -1;26968 -1;29605 -1;31889 -1;34325 -1;33929 -1;36118 -1;39874 -1;40299 -1;38766 -1;39\
    723 -1;40164 -1;40779 -1;44252 -1;44538 -1;44656 -1;44736 -1;39690 -1;41788 -1;45389 -1;45\
    589 -1;42448 -1;43045 -1;46290 -1;46344 -1;46472 -1;46531 -1;46689 -1;46805 -1;46909 -1;46\
    997 -1;47074 -1;47136 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14171 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1098961) 67108864, degreeTerms% "14171 1;1\
    4173 -1;30776 -1;31592 -1;31966 -1;34532 -1;38766 -2;39723 -2;40164 -2;40779 -2;44252 -1;4\
    4538 -1;44656 -1;44736 -1;44339 -1;45686 -1;45823 -1;45979 -1;46472 -2;46531 -2;46689 -2;4\
    6805 -2;46909 -1;46997 -1;47074 -1;47136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14173 B16320.0;30776 B16320.49;31592 B16320.67;31966 B16320.51;34532 B16320.52;38766 B16320.9;\
    39723 B16320.10;40164 B16320.11;40779 B16320.12;38766 B16320.37;39723 B16320.38;40164 B16320.3\
    9;40779 B16320.40;44252 B16320.13;44538 B16320.14;44656 B16320.15;44736 B16320.16;44339 B16320\
    .53;45686 B16320.68;45823 B16320.55;45979 B16320.56;46472 B16320.25;46531 B16320.26;46689 B163\
    20.27;46805 B16320.28;46472 B16320.45;46531 B16320.69;46689 B16320.47;46805 B16320.70;46909 B1\
    6320.29;46997 B16320.30;47074 B16320.31;47136 B16320.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14171 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-302367) 16777216, degreeTerms% "14171 1;14172 \
    -1;37911 -1;38691 -1;44026 -1;45040 -1;39690 -2;41788 -2;45389 -2;45589 -2;42448 -1;43045 -1;4\
    6290 -1;46344 -1;44339 -1;45686 -1;45823 -1;45979 -1;46472 -2;46531 -2;46689 -2;46805 -2;4690\
    9 -1;46997 -1;47074 -1;47136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14172 B16320.0;37911 B16320.57;38691 B16320.58;44026 B16320.59;45040 B16320.60;39690 B163\
      20.17;41788 B16320.18;45389 B16320.19;45589 B16320.83;39690 B16320.41;41788 B16320.42;45\
      389 B16320.43;45589 B16320.84;42448 B16320.21;43045 B16320.22;46290 B16320.23;46344 B163\
      20.85;44339 B16320.53;45686 B16320.68;45823 B16320.55;45979 B16320.56;46472 B16320.25;46\
      531 B16320.26;46689 B16320.27;46805 B16320.28;46472 B16320.45;46531 B16320.69;46689 B163\
      20.47;46805 B16320.70;46909 B16320.29;46997 B16320.30;47074 B16320.31;47136 B16320.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16368
end
end
